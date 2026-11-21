module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmmppppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmppppmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-17074900711) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-1470140051) 12500000000)),
    .box (0, 4, 9) false ((mkRat (-970898407) 12500000000)),
    .box (1, 6, 8) true ((mkRat (9937059831) 200000000000)),
    .box (3, 5, 8) false ((mkRat (2425617505381) 181400000000000)),
    .box (3, 6, 8) false ((mkRat (15189052201) 200000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), false)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 1, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (310337) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (2480602627) 2834375000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (976229) 1000000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (3877) 12500))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (440903) 500000))),
    (.cap (0, 2, 4) true .box, ((mkRat (976229) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (30973139) 31250000))),
    (.cap (0, 3, 5) true .box, ((mkRat (6018543421) 7812500000))),
    (.cap (0, 3, 7) true .box, ((mkRat (25192365023) 31250000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (956500831) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (165095831) 200000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (256988557) 500000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (11150956019) 15625000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [47, 8, 11], ⟨areaIndex (3, 4, 5), false, ((mkRat (619141) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [51, 39, 18], ⟨areaIndex (0, 4, 9), false, ((mkRat (15987) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 11, 6, 8, 47], ⟨areaIndex (0, 2, 5), true, ((mkRat (24021) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [7, 17, 10, 12, 50], ⟨areaIndex (0, 3, 8), true, ((mkRat (11501) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [35, 0, 22, 9, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (95007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 26, 7, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (140803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [33, 12, 38, 7, 50], ⟨areaIndex (3, 4, 8), true, ((mkRat (11501) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [37, 12, 38, 57, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (63953) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [19, 11, 30, 1, 20, 7, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (136531) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [60, 2, 12, 62, 57, 23, 47], ⟨areaIndex (1, 5, 8), true, ((mkRat (149557) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 4 8 9), [12, 29, 18, 24, 13, 28, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (49569) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [59, 56, 7, 20, 1, 30, 42], ⟨areaIndex (2, 4, 5), true, ((mkRat (30217) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [61, 34, 40, 7, 18, 33, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (83537) 500000))⟩⟩,
    ⟨.relation (.six 3 7 0 4 8 9), [64, 10, 18, 33, 13, 37, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (24093) 250000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 7 9), [29, 12, 66, 25, 4, 38, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (53013) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 40, 25, 66, 12, 29, 45], ⟨areaIndex (4, 7, 9), true, ((mkRat (100621) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 40, 33, 18, 10, 68, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (143147) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [60, 7, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (33723) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [31, 21, 58], ⟨areaIndex (1, 2, 3), true, ((mkRat (281007) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 67, 69], ⟨areaIndex (3, 4, 7), true, ((mkRat (289993) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 4, 1) true)) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1023) 1000)⟩, [72, 52], ⟨areaIndex (2, 3, 4), true, ((mkRat (139823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [41, 20, 56, 2, 7, 59, 74], ⟨areaIndex (3, 4, 5), true, ((mkRat (209973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 62, 8, 2, 13, 26, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (59197) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [44, 29, 66, 4, 12, 25, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (148893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 75, 11, 8, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (86021) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [78, 35, 14, 9, 0, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (112239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [78, 35, 14, 9, 7, 75], ⟨areaIndex (3, 4, 6), true, ((mkRat (146649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 1, false⟩, [51, 77, 18, 13, 43, 45], ⟨areaIndex (0, 1, 9), false, ((mkRat (658351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [51, 77, 18, 13, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (583587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 77, 18, 13, 10, 73, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (74371) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [53, 77, 70, 34, 62, 23, 63], ⟨areaIndex (1, 5, 9), true, ((mkRat (27363) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [42, 79, 9], ⟨areaIndex (0, 1, 6), false, ((mkRat (794761) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [81, 84, 15], ⟨areaIndex (0, 1, 5), false, ((mkRat (455899) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [76, 11, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (152197) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [31, 21, 79], ⟨areaIndex (1, 2, 3), true, ((mkRat (298239) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 83, 69], ⟨areaIndex (3, 4, 7), true, ((mkRat (342363) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 70, 77], ⟨areaIndex (3, 4, 8), true, ((mkRat (4813) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 26, 7, 82], ⟨areaIndex (1, 3, 4), true, ((mkRat (154289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [30, 11, 65, 8, 54], ⟨areaIndex (0, 2, 5), true, ((mkRat (48187) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [37, 12, 38, 71, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (134383) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [88, 11, 30, 1, 20, 7, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (34591) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [91, 92, 7, 20, 1, 30, 42], ⟨areaIndex (2, 4, 5), true, ((mkRat (3819) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [93, 34, 40, 7, 18, 89, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (7047) 40000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [91, 14, 7, 27, 1, 35, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (10439) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 40, 25, 96, 12, 29, 45], ⟨areaIndex (4, 7, 9), true, ((mkRat (101581) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 40, 89, 18, 10, 77, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (161811) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [90, 7, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (86949) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 7, 82], ⟨areaIndex (0, 3, 9), true, ((mkRat (192299) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [97, 11, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (29039) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 83, 98], ⟨areaIndex (3, 4, 7), true, ((mkRat (343323) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 99, 77], ⟨areaIndex (3, 4, 8), true, ((mkRat (50463) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 94, 8, 2, 87, 26, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (122249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [85, 27, 14, 2, 7, 91, 80], ⟨areaIndex (3, 4, 5), true, ((mkRat (232793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 106, 11, 8, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (166337) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [107, 35, 14, 9, 42, 86], ⟨areaIndex (0, 1, 6), false, ((mkRat (196043) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [107, 35, 14, 9, 0, 94], ⟨areaIndex (1, 3, 6), true, ((mkRat (14543) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [107, 35, 14, 9, 7, 106], ⟨areaIndex (3, 4, 6), true, ((mkRat (154869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 77, 18, 87, 10, 103, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (619) 4000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [105, 11, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (308249) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [31, 21, 109], ⟨areaIndex (1, 2, 3), true, ((mkRat (37793) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 111, 98], ⟨areaIndex (3, 4, 7), true, ((mkRat (349331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [30, 11, 95, 8, 54], ⟨areaIndex (0, 2, 5), true, ((mkRat (96977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [37, 12, 38, 100, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (147091) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [113, 11, 30, 1, 20, 7, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (27751) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [91, 115, 7, 20, 1, 30, 42], ⟨areaIndex (2, 4, 5), true, ((mkRat (122301) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [116, 34, 40, 7, 18, 114, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (178739) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 40, 25, 119, 12, 29, 45], ⟨areaIndex (4, 7, 9), true, ((mkRat (25463) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 40, 114, 18, 10, 77, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (162489) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [104, 7, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (453409) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 111, 120], ⟨areaIndex (3, 4, 7), true, ((mkRat (174801) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 121, 77], ⟨areaIndex (3, 4, 8), true, ((mkRat (202191) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 117, 8, 2, 112, 26, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (61433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [108, 27, 14, 2, 7, 91, 110], ⟨areaIndex (3, 4, 5), true, ((mkRat (239853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 126, 11, 8, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (41143) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [47, 110, 102, 9, 42, 43], ⟨areaIndex (0, 1, 6), false, ((mkRat (779019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [127, 35, 14, 9, 0, 117], ⟨areaIndex (1, 3, 6), true, ((mkRat (117647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [127, 35, 14, 9, 7, 126], ⟨areaIndex (3, 4, 6), true, ((mkRat (157527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 77, 18, 112, 10, 123, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (77729) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [125, 11, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (154433) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [31, 21, 129], ⟨areaIndex (1, 2, 3), true, ((mkRat (303647) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 131, 120], ⟨areaIndex (3, 4, 7), true, ((mkRat (35031) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [30, 11, 118, 8, 54], ⟨areaIndex (0, 2, 5), true, ((mkRat (97019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [37, 12, 38, 122, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (149523) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [133, 11, 30, 1, 20, 7, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (138879) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [91, 135, 7, 20, 1, 30, 42], ⟨areaIndex (2, 4, 5), true, ((mkRat (30577) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [136, 34, 40, 7, 18, 134, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (11199) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 40, 25, 139, 12, 29, 45], ⟨areaIndex (4, 7, 9), true, ((mkRat (50949) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 40, 134, 18, 10, 77, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (20323) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [124, 7, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (454087) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 131, 140], ⟨areaIndex (3, 4, 7), true, ((mkRat (87589) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 141, 77], ⟨areaIndex (3, 4, 8), true, ((mkRat (404477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 137, 8, 2, 132, 26, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (122979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [128, 27, 14, 2, 7, 91, 130], ⟨areaIndex (3, 4, 5), true, ((mkRat (7523) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 146, 11, 8, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (131481) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [47, 130, 102, 9, 42, 43], ⟨areaIndex (0, 1, 6), false, ((mkRat (776337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [147, 35, 14, 9, 0, 137], ⟨areaIndex (1, 3, 6), true, ((mkRat (117823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [147, 35, 14, 9, 7, 146], ⟨areaIndex (3, 4, 6), true, ((mkRat (19733) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [147, 35, 14, 9, 132, 34, 145], ⟨areaIndex (4, 6, 9), true, ((mkRat (63889) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 77, 18, 132, 10, 143, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (155543) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [145, 11, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (308979) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [31, 21, 149], ⟨areaIndex (1, 2, 3), true, ((mkRat (303823) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 152, 140], ⟨areaIndex (3, 4, 7), true, ((mkRat (350441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [30, 11, 138, 8, 54], ⟨areaIndex (0, 2, 5), true, ((mkRat (97023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [37, 12, 38, 142, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (149611) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [154, 11, 30, 1, 20, 7, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (8681) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [157, 34, 40, 7, 18, 155, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (44803) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 40, 25, 159, 12, 29, 45], ⟨areaIndex (4, 7, 9), true, ((mkRat (101901) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 40, 155, 18, 10, 77, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (162597) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [138, 156, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (312331) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [144, 7, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (227091) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 152, 160], ⟨areaIndex (3, 4, 7), true, ((mkRat (87611) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 161, 77], ⟨areaIndex (3, 4, 8), true, ((mkRat (40449) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [148, 27, 14, 2, 7, 91, 150], ⟨areaIndex (3, 4, 5), true, ((mkRat (9643) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [148, 27, 14, 2, 153, 26, 151], ⟨areaIndex (4, 5, 9), true, ((mkRat (123039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 166, 11, 8, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (328533) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [47, 150, 102, 9, 42, 43], ⟨areaIndex (0, 1, 6), false, ((mkRat (775997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [168, 35, 14, 9, 0, 158], ⟨areaIndex (1, 3, 6), true, ((mkRat (58943) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [168, 35, 14, 9, 7, 166], ⟨areaIndex (3, 4, 6), true, ((mkRat (157993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [168, 35, 14, 9, 153, 34, 167], ⟨areaIndex (4, 6, 9), true, ((mkRat (6391) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [49, 36, 16, 9, 18, 161, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (25257) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 77, 18, 153, 10, 164, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (155553) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [167, 11, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (309039) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [31, 21, 170], ⟨areaIndex (1, 2, 3), true, ((mkRat (151943) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 174, 160], ⟨areaIndex (3, 4, 7), true, ((mkRat (175227) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [37, 12, 38, 163, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (18703) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [176, 11, 30, 1, 20, 7, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (69451) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [165, 2, 12, 179, 163, 23, 47], ⟨areaIndex (1, 5, 8), true, ((mkRat (177829) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [178, 34, 40, 7, 18, 177, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (35843) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 40, 25, 181, 12, 29, 45], ⟨areaIndex (4, 7, 9), true, ((mkRat (50951) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 40, 177, 18, 10, 77, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (81299) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [165, 7, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (90839) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 174, 182], ⟨areaIndex (3, 4, 7), true, ((mkRat (70091) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 183, 77], ⟨areaIndex (3, 4, 8), true, ((mkRat (404491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [169, 27, 14, 2, 7, 91, 171], ⟨areaIndex (3, 4, 5), true, ((mkRat (241129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [169, 27, 14, 2, 175, 26, 172], ⟨areaIndex (4, 5, 9), true, ((mkRat (15383) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 187, 11, 8, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (164253) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [47, 171, 102, 9, 42, 43], ⟨areaIndex (0, 1, 6), false, ((mkRat (775867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [189, 35, 14, 9, 7, 187], ⟨areaIndex (3, 4, 6), true, ((mkRat (79007) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [189, 35, 14, 9, 175, 34, 188], ⟨areaIndex (4, 6, 9), true, ((mkRat (25567) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 77, 18, 175, 10, 185, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (77777) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [53, 77, 183, 34, 179, 23, 180], ⟨areaIndex (1, 5, 9), true, ((mkRat (113631) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [81, 194, 15], ⟨areaIndex (0, 1, 5), false, ((mkRat (11293) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [188, 11, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (38633) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 193, 182], ⟨areaIndex (3, 4, 7), true, ((mkRat (43807) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 9), [91, 18, 34, 3, 26, 184, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (7337) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [193, 198, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (197647) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [190, 27, 14, 2, 7, 91, 191], ⟨areaIndex (3, 4, 5), true, ((mkRat (120573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [190, 27, 14, 2, 196, 26, 192], ⟨areaIndex (4, 5, 9), true, ((mkRat (61537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 200, 11, 8, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (131399) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [47, 191, 102, 9, 42, 43], ⟨areaIndex (0, 1, 6), false, ((mkRat (155169) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [202, 35, 14, 9, 7, 200], ⟨areaIndex (3, 4, 6), true, ((mkRat (7901) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [202, 35, 14, 9, 196, 34, 201], ⟨areaIndex (4, 6, 9), true, ((mkRat (127841) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [201, 11, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (154537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [203, 27, 14, 2, 7, 91, 204], ⟨areaIndex (3, 4, 5), true, ((mkRat (241149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [203, 27, 14, 2, 206, 26, 205], ⟨areaIndex (4, 5, 9), true, ((mkRat (123077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 207, 11, 8, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (20531) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [47, 207, 11, 8, 12, 186], ⟨areaIndex (4, 5, 8), true, ((mkRat (206807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [47, 204, 102, 9, 42, 43], ⟨areaIndex (0, 1, 6), false, ((mkRat (775839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [209, 35, 14, 9, 7, 207], ⟨areaIndex (3, 4, 6), true, ((mkRat (158021) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [208, 11, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (309077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [211, 27, 14, 2, 7, 91, 212], ⟨areaIndex (3, 4, 5), true, ((mkRat (4823) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 214, 11, 8, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (656991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [215, 35, 14, 9, 7, 214], ⟨areaIndex (3, 4, 6), true, ((mkRat (79011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [215, 35, 14, 9, 213, 34, 208], ⟨areaIndex (4, 6, 9), true, ((mkRat (31961) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [47, 216, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (740119) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [77, 217, 173], ⟨areaIndex (4, 6, 8), true, ((mkRat (75553) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 162 (0, 2, 4) true, [((mkRat (-312331) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 12 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 1, 8) false, [((mkRat (-347) 500), []), (1, [0, 10])]⟩,
    ⟨.endpoint 32 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 37 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 197 (3, 4, 7) false, [((mkRat (-168807) 125000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 199 (1, 3, 7) true, [((mkRat (-197647) 500000), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 186 (3, 4, 8) false, [((mkRat (-1404491) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 195 (0, 1, 5) false, [((mkRat (11293) 25000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 210 (4, 5, 8) true, [((mkRat (-206807) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 219 (4, 6, 8) true, [((mkRat (-75553) 200000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 77 (4, 8, 9) false, [((mkRat (-148893) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 34 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 183 (3, 8, 9) true, [((mkRat (-81299) 500000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 101 (0, 3, 9) true, [((mkRat (-192299) 500000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 102 (0, 4, 6) false, [((mkRat (-29039) 100000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 218 (0, 4, 6) false, [((mkRat (740119) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .extremeSum, [((mkRat (-17029) 10000), []), (1, [8]), (1, [11])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩,
    ⟨.endpoint 25 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 20 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 36 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 9 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 38 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 8 (0, 3, 5) true, [((mkRat (-279) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 11 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩],
    [⟨0, 1, true, ((mkRat (312331) 1000000))⟩,
    ⟨1, 3, false, ((mkRat (310083) 1000000))⟩,
    ⟨1, 10, true, ((mkRat (375163) 500000))⟩,
    ⟨2, 0, true, ((mkRat (787021) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (195243) 200000))⟩,
    ⟨4, 8, true, ((mkRat (199327) 250000))⟩,
    ⟨4, 9, true, ((mkRat (467749) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (240827) 500000))⟩,
    ⟨6, 9, true, ((mkRat (245279) 500000))⟩,
    ⟨7, 11, true, ((mkRat (82391) 125000))⟩,
    ⟨8, 4, false, ((mkRat (286981) 500000))⟩,
    ⟨9, 5, false, ((mkRat (751601) 1000000))⟩,
    ⟨10, 7, false, ((mkRat (521093) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (811243) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (385021) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (397339) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (780819) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (105319) 250000))⟩,
    ⟨15, 6, true, ((mkRat (3017) 10000))⟩,
    ⟨16, 6, false, ((mkRat (450851) 500000))⟩,
    ⟨17, 8, true, ((mkRat (21713) 25000))⟩,
    ⟨18, 11, true, ((mkRat (7029) 10000))⟩,
    ⟨19, 11, true, ((mkRat (175811) 250000))⟩,
    ⟨1, 3, false, ((mkRat (267057) 1000000))⟩,
    ⟨1, 10, true, ((mkRat (759401) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (36657) 40000))⟩,
    ⟨20, 0, false, ((mkRat (195527) 200000))⟩,
    ⟨21, 4, false, ((mkRat (10981) 20000))⟩,
    ⟨21, 5, false, ((mkRat (748131) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (737823) 1000000))⟩,
    ⟨22, 6, false, ((mkRat (883089) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (194423) 250000))⟩,
    ⟨23, 7, true, ((mkRat (121741) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (301711) 1000000))⟩,
    ⟨16, 6, false, ((mkRat (879281) 1000000))⟩,
    ⟨17, 8, true, ((mkRat (175519) 200000))⟩,
    ⟨24, 2, true, ((mkRat (101481) 1000000))⟩,
    ⟨25, 3, true, ((mkRat (95127) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (227203) 250000))⟩,
    ⟨4, 10, false, ((mkRat (176173) 200000))⟩,
    ⟨6, 9, true, ((mkRat (19871) 40000))⟩,
    ⟨26, 9, false, ((mkRat (22041) 25000))⟩,
    ⟨20, 0, false, ((mkRat (977601) 1000000))⟩,
    ⟨21, 4, false, ((mkRat (271843) 500000))⟩,
    ⟨9, 5, false, ((mkRat (921) 1250))⟩,
    ⟨10, 7, false, ((mkRat (519223) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (405253) 500000))⟩,
    ⟨12, 12, true, ((mkRat (48683) 125000))⟩,
    ⟨12, 13, true, ((mkRat (106251) 250000))⟩,
    ⟨13, 12, false, ((mkRat (388071) 500000))⟩,
    ⟨27, 5, true, ((mkRat (145589) 500000))⟩,
    ⟨23, 7, true, ((mkRat (123617) 1000000))⟩,
    ⟨28, 4, true, ((mkRat (60349) 500000))⟩,
    ⟨15, 6, true, ((mkRat (302149) 1000000))⟩,
    ⟨16, 6, false, ((mkRat (439391) 500000))⟩,
    ⟨29, 2, false, ((mkRat (401017) 1000000))⟩,
    ⟨17, 8, true, ((mkRat (878607) 1000000))⟩,
    ⟨17, 10, false, ((mkRat (440397) 500000))⟩,
    ⟨30, 9, false, ((mkRat (88163) 100000))⟩,
    ⟨19, 11, true, ((mkRat (707553) 1000000))⟩],
    [((mkRat (787021) 1000000), (mkRat (977601) 1000000)), ((mkRat (312331) 1000000), (mkRat (227203) 250000)), ((mkRat (101481) 1000000), (mkRat (401017) 1000000)), ((mkRat (95127) 1000000), (mkRat (267057) 1000000)), ((mkRat (60349) 500000), (mkRat (271843) 500000)), ((mkRat (145589) 500000), (mkRat (921) 1250)), ((mkRat (302149) 1000000), (mkRat (439391) 500000)), ((mkRat (123617) 1000000), (mkRat (519223) 1000000)), ((mkRat (878607) 1000000), 1), ((mkRat (19871) 40000), (mkRat (88163) 100000)), ((mkRat (759401) 1000000), (mkRat (440397) 500000)), ((mkRat (707553) 1000000), 1), ((mkRat (48683) 125000), (mkRat (388071) 500000)), ((mkRat (106251) 250000), (mkRat (405253) 500000))]⟩⟩

def bittt_node_rmpppmmmmppppmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-56878931793) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-163486863289) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-86506349579) 500000000000)),
    .box (1, 5, 8) true ((mkRat (5067761427) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (9903557243) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-55389695021) 500000000000)),
    .box (1, 8, 9) false ((mkRat (82703484721) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (19541197761) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-59087614287) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (13520735881) 500000000000)),
    .box (4, 5, 7) true ((mkRat (780566671) 40000000000)),
    .box (4, 6, 7) true ((mkRat (3535124683) 200000000000)),
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 5), [], 6, ((4, 5, 6), true)⟩ false ((mkRat (49642408929) 200000000000)),
    .capacity ⟨(1, 4, 9), [], 6, ((1, 6, 9), true)⟩ false ((mkRat (261981120987) 1000000000000)),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (787021) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 8) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (38314543343) 125000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (312331) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (892905603031) 1000000000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (177169816251) 500000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (222113880003) 250000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (977601) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (261075190257) 1000000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (977601) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (430532547597) 500000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (227203) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (990346416913) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (362275723131) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (792468083033) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (38109731383) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (813486605769) 1000000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (80747467629) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (705936727173) 1000000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [44, 7, 11], ⟨areaIndex (3, 4, 5), false, ((mkRat (618347) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [48, 36, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (627487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 1, 11, 0, 44], ⟨areaIndex (0, 1, 5), true, ((mkRat (50053) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 11, 5, 7, 44], ⟨areaIndex (0, 2, 5), true, ((mkRat (96723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [18, 53, 19, 0, 38], ⟨areaIndex (1, 3, 5), true, ((mkRat (56909) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [32, 0, 55, 8, 45], ⟨areaIndex (1, 3, 6), true, ((mkRat (115627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 24, 6, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (146121) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [30, 12, 35, 6, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (290389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [34, 12, 35, 10, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (34527) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [18, 11, 27, 1, 19, 6, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (148473) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 4 7 8), [35, 3, 59, 24, 12, 26, 47], ⟨areaIndex (1, 8, 9), true, ((mkRat (13893) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [57, 54, 6, 19, 1, 27, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (125941) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [59, 31, 37, 6, 17, 30, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (8629) 50000))⟩⟩,
    ⟨.relation (.six 3 7 0 1 8 9), [61, 9, 17, 21, 3, 34, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (99251) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 7 9), [26, 12, 63, 23, 3, 35, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (111597) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 37, 23, 63, 12, 26, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (2591) 25000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 37, 30, 17, 9, 65, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (2298) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [58, 6, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (369807) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [28, 20, 56], ⟨areaIndex (1, 2, 3), true, ((mkRat (301627) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 64, 66], ⟨areaIndex (3, 4, 7), true, ((mkRat (295891) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 4, 1) true)) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1023) 1000)⟩, [69, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (91293) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [38, 19, 54, 53, 6, 57, 71], ⟨areaIndex (3, 4, 5), true, ((mkRat (571) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [39, 60, 7, 53, 13, 24, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (3789) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [41, 26, 63, 3, 12, 23, 35], ⟨areaIndex (4, 8, 9), true, ((mkRat (150173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [44, 72, 11, 7, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (668947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [75, 32, 14, 8, 0, 60], ⟨areaIndex (1, 3, 6), true, ((mkRat (16257) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [75, 32, 14, 8, 6, 72], ⟨areaIndex (3, 4, 6), true, ((mkRat (9743) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 1, false⟩, [48, 74, 17, 13, 40, 42], ⟨areaIndex (0, 1, 9), false, ((mkRat (633517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [48, 74, 17, 13, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (285157) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 74, 17, 13, 9, 70, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (150531) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [39, 76, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (150909) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [73, 11, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (19203) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [28, 20, 76], ⟨areaIndex (1, 2, 3), true, ((mkRat (39507) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 80, 66], ⟨areaIndex (3, 4, 7), true, ((mkRat (347171) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 67, 74], ⟨areaIndex (3, 4, 8), true, ((mkRat (78049) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 24, 6, 79], ⟨areaIndex (1, 3, 4), true, ((mkRat (160769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [27, 11, 62, 7, 51], ⟨areaIndex (0, 2, 5), true, ((mkRat (49393) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [34, 12, 35, 68, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (28029) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [83, 11, 27, 1, 19, 6, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (30453) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [86, 87, 6, 19, 1, 27, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (127729) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [88, 31, 37, 6, 17, 84, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (18183) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [86, 14, 6, 25, 1, 32, 39], ⟨areaIndex (4, 5, 6), true, ((mkRat (27271) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 37, 23, 91, 12, 26, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (104639) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 37, 84, 17, 9, 74, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (165023) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [84, 6, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (287333) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [85, 6, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (469663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [31, 6, 79], ⟨areaIndex (0, 3, 9), true, ((mkRat (415591) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [92, 11, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (73771) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 80, 93], ⟨areaIndex (3, 4, 7), true, ((mkRat (34817) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 94, 74], ⟨areaIndex (3, 4, 8), true, ((mkRat (102049) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [39, 89, 7, 53, 82, 24, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (126369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [81, 25, 14, 53, 6, 86, 77], ⟨areaIndex (3, 4, 5), true, ((mkRat (247329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [44, 102, 11, 7, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (325009) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [103, 32, 14, 8, 0, 89], ⟨areaIndex (1, 3, 6), true, ((mkRat (67193) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [103, 32, 14, 8, 6, 102], ⟨areaIndex (3, 4, 6), true, ((mkRat (2549) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 74, 17, 82, 95, 99, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (79023) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [39, 104, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (150043) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [101, 11, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (312369) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [28, 20, 104], ⟨areaIndex (1, 2, 3), true, ((mkRat (160193) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 106, 93], ⟨areaIndex (3, 4, 7), true, ((mkRat (71137) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [27, 11, 90, 7, 51], ⟨areaIndex (0, 2, 5), true, ((mkRat (99593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [34, 12, 35, 96, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (1533) 10000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [109, 11, 27, 1, 19, 6, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (38177) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [86, 111, 6, 19, 1, 27, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (63931) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [112, 31, 37, 6, 17, 110, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (46171) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 37, 23, 115, 12, 26, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (104947) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 37, 110, 17, 95, 74, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (2612) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [110, 6, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (295847) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [100, 6, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (243807) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 106, 116], ⟨areaIndex (3, 4, 7), true, ((mkRat (355993) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 117, 74], ⟨areaIndex (3, 4, 8), true, ((mkRat (410341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [39, 113, 7, 53, 108, 24, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (63633) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [107, 25, 14, 53, 6, 86, 105], ⟨areaIndex (3, 4, 5), true, ((mkRat (251843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [44, 123, 11, 7, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (10086) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [124, 32, 14, 8, 0, 113], ⟨areaIndex (1, 3, 6), true, ((mkRat (13539) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [124, 32, 14, 8, 6, 123], ⟨areaIndex (3, 4, 6), true, ((mkRat (164927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 74, 17, 108, 118, 120, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (2508) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [39, 125, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (749211) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [122, 11, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (156633) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [28, 20, 125], ⟨areaIndex (1, 2, 3), true, ((mkRat (32139) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 127, 116], ⟨areaIndex (3, 4, 7), true, ((mkRat (358459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [27, 11, 114, 7, 51], ⟨areaIndex (0, 2, 5), true, ((mkRat (99653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [34, 12, 35, 119, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (31133) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [130, 11, 27, 1, 19, 6, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (152811) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [86, 132, 6, 19, 1, 27, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (1998) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [133, 31, 37, 6, 17, 131, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (185361) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 37, 23, 136, 12, 26, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (5251) 50000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 37, 131, 17, 118, 74, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (168781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [131, 6, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (298621) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [121, 6, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (489759) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 127, 137], ⟨areaIndex (3, 4, 7), true, ((mkRat (89633) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 138, 74], ⟨areaIndex (3, 4, 8), true, ((mkRat (205977) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [39, 134, 7, 53, 129, 24, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (12743) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [128, 25, 14, 53, 6, 86, 126], ⟨areaIndex (3, 4, 5), true, ((mkRat (50441) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [44, 144, 11, 7, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (322571) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [44, 126, 98, 8, 39, 40], ⟨areaIndex (0, 1, 6), false, ((mkRat (747511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [145, 32, 14, 8, 0, 134], ⟨areaIndex (1, 3, 6), true, ((mkRat (3387) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [145, 32, 14, 8, 6, 144], ⟨areaIndex (3, 4, 6), true, ((mkRat (10317) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 74, 17, 129, 139, 141, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (80657) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [143, 11, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (31343) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [28, 20, 147], ⟨areaIndex (1, 2, 3), true, ((mkRat (8037) 25000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 149, 137], ⟨areaIndex (3, 4, 7), true, ((mkRat (179667) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [27, 11, 135, 7, 51], ⟨areaIndex (0, 2, 5), true, ((mkRat (49829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [34, 12, 35, 140, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (38987) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [151, 11, 27, 1, 19, 6, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (7641) 50000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [86, 153, 6, 19, 1, 27, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (127873) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [154, 31, 37, 6, 17, 152, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (92757) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 37, 23, 157, 12, 26, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (105037) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 37, 152, 17, 139, 74, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (169303) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [156, 153, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (320531) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [152, 6, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (37437) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [142, 6, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (122843) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 149, 158], ⟨areaIndex (3, 4, 7), true, ((mkRat (359351) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 159, 74], ⟨areaIndex (3, 4, 8), true, ((mkRat (103119) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [39, 155, 7, 53, 150, 24, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (127457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [146, 25, 14, 53, 6, 86, 148], ⟨areaIndex (3, 4, 5), true, ((mkRat (15777) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [44, 166, 11, 7, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (128983) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [44, 148, 98, 8, 39, 40], ⟨areaIndex (0, 1, 6), false, ((mkRat (747367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [167, 32, 14, 8, 0, 155], ⟨areaIndex (1, 3, 6), true, ((mkRat (135529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [167, 32, 14, 8, 6, 166], ⟨areaIndex (3, 4, 6), true, ((mkRat (165163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 74, 17, 150, 161, 163, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (161569) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [165, 11, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (313457) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [28, 20, 169], ⟨areaIndex (1, 2, 3), true, ((mkRat (321529) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 171, 158], ⟨areaIndex (3, 4, 7), true, ((mkRat (179803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [34, 12, 35, 162, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (488) 3125))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [173, 11, 27, 1, 19, 6, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (6113) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [175, 31, 37, 6, 17, 174, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (92789) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 37, 23, 177, 12, 26, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (26261) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [174, 6, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (37471) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [164, 6, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (245947) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 171, 178], ⟨areaIndex (3, 4, 7), true, ((mkRat (359613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [39, 176, 7, 53, 172, 24, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (127463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [168, 25, 14, 53, 6, 86, 170], ⟨areaIndex (3, 4, 5), true, ((mkRat (126231) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [44, 183, 11, 7, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (128977) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [44, 170, 98, 8, 39, 40], ⟨areaIndex (0, 1, 6), false, ((mkRat (373639) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [184, 32, 14, 8, 6, 183], ⟨areaIndex (3, 4, 6), true, ((mkRat (6607) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 74, 17, 172, 179, 181, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (3233) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [182, 11, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (313463) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 187, 178], ⟨areaIndex (3, 4, 7), true, ((mkRat (179847) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [34, 12, 35, 180, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (156229) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [190, 31, 37, 6, 17, 189, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (92799) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 37, 23, 191, 12, 26, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (52523) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 37, 189, 17, 179, 74, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (169519) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [189, 6, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (18741) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 187, 192], ⟨areaIndex (3, 4, 7), true, ((mkRat (22481) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 193, 74], ⟨areaIndex (3, 4, 8), true, ((mkRat (103173) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [39, 176, 7, 53, 188, 24, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (15933) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [185, 25, 14, 53, 6, 86, 186], ⟨areaIndex (3, 4, 5), true, ((mkRat (126237) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [44, 198, 11, 7, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (644873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [44, 186, 98, 8, 39, 40], ⟨areaIndex (0, 1, 6), false, ((mkRat (373633) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [199, 32, 14, 8, 0, 176], ⟨areaIndex (1, 3, 6), true, ((mkRat (135539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [199, 32, 14, 8, 6, 198], ⟨areaIndex (3, 4, 6), true, ((mkRat (8259) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [199, 32, 14, 8, 188, 31, 197], ⟨areaIndex (4, 6, 9), true, ((mkRat (32441) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 74, 17, 188, 194, 195, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (6467) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [197, 11, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (39183) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [28, 20, 201], ⟨areaIndex (1, 2, 3), true, ((mkRat (321539) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 204, 192], ⟨areaIndex (3, 4, 7), true, ((mkRat (359721) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [206, 11, 27, 1, 19, 6, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (76413) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 37, 207, 17, 194, 74, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (2649) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [207, 6, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (299883) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [196, 6, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (49211) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 209, 74], ⟨areaIndex (3, 4, 8), true, ((mkRat (412709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [200, 25, 14, 53, 6, 86, 202], ⟨areaIndex (3, 4, 5), true, ((mkRat (252477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [44, 213, 11, 7, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (64487) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [214, 32, 14, 8, 6, 213], ⟨areaIndex (3, 4, 6), true, ((mkRat (165181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 74, 17, 205, 210, 207, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (161683) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [44, 215, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (366083) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 216, 192], ⟨areaIndex (3, 4, 7), true, ((mkRat (359729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [34, 12, 35, 211, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (156257) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [212, 53, 12, 208, 211, 22, 44], ⟨areaIndex (1, 5, 8), true, ((mkRat (12189) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [219, 31, 37, 6, 17, 218, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (185607) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 37, 23, 221, 12, 26, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (105047) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 37, 218, 17, 210, 74, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (169541) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [218, 6, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (299891) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [212, 6, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (492127) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 216, 222], ⟨areaIndex (3, 4, 7), true, ((mkRat (35973) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 223, 74], ⟨areaIndex (3, 4, 8), true, ((mkRat (206357) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [39, 208, 7, 53, 12, 23, 227], ⟨areaIndex (4, 5, 8), true, ((mkRat (219691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [46, 33, 16, 8, 17, 223, 37], ⟨areaIndex (6, 8, 9), true, ((mkRat (50991) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 74, 17, 205, 224, 226, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (80843) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [50, 74, 223, 31, 208, 22, 220], ⟨areaIndex (1, 5, 9), true, ((mkRat (119167) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [78, 231, 15], ⟨areaIndex (0, 1, 5), false, ((mkRat (8427) 20000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 230, 222], ⟨areaIndex (3, 4, 7), true, ((mkRat (359733) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [74, 203, 229], ⟨areaIndex (4, 6, 8), true, ((mkRat (381919) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 9), [86, 17, 31, 2, 24, 225, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (7699) 50000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 37, 233, 17, 224, 74, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (84771) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [230, 235, 26], ⟨areaIndex (1, 3, 7), true, ((mkRat (204333) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 160 (0, 2, 4) true, [((mkRat (-320531) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 12 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 8) false, [((mkRat (-347) 500), []), (1, [0, 10])]⟩,
    ⟨.endpoint 29 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 34 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 233 (3, 4, 7) false, [((mkRat (-1359733) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 237 (1, 3, 7) true, [((mkRat (-204333) 500000), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 35 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 23 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 232 (0, 1, 5) false, [((mkRat (8427) 20000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 228 (4, 5, 8) true, [((mkRat (-219691) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 234 (4, 6, 8) true, [((mkRat (-381919) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 74 (4, 8, 9) false, [((mkRat (-150173) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 31 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 236 (3, 8, 9) true, [((mkRat (-84771) 500000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 7 (0, 3, 5) true, [((mkRat (-279) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 8 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 11 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 97 (0, 3, 9) true, [((mkRat (-415591) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 98 (0, 4, 6) false, [((mkRat (-73771) 250000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 217 (0, 4, 6) false, [((mkRat (366083) 500000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 2, true, ((mkRat (102331) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (320531) 1000000))⟩,
    ⟨2, 3, false, ((mkRat (264001) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (761307) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (31517) 40000))⟩,
    ⟨4, 1, false, ((mkRat (453893) 500000))⟩,
    ⟨5, 10, false, ((mkRat (440331) 500000))⟩,
    ⟨6, 9, true, ((mkRat (499881) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (510997) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (88161) 100000))⟩,
    ⟨9, 0, false, ((mkRat (974389) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (13369) 25000))⟩,
    ⟨11, 5, false, ((mkRat (72033) 100000))⟩,
    ⟨12, 7, false, ((mkRat (513811) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (202207) 250000))⟩,
    ⟨14, 12, true, ((mkRat (195717) 500000))⟩,
    ⟨14, 13, true, ((mkRat (427183) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (153589) 200000))⟩,
    ⟨16, 5, true, ((mkRat (291351) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (123919) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (24143) 200000))⟩,
    ⟨19, 13, true, ((mkRat (227823) 500000))⟩,
    ⟨20, 6, true, ((mkRat (38359) 125000))⟩,
    ⟨21, 6, false, ((mkRat (867813) 1000000))⟩,
    ⟨22, 8, true, ((mkRat (110081) 125000))⟩,
    ⟨23, 11, true, ((mkRat (708063) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (102447) 1000000))⟩,
    ⟨2, 3, false, ((mkRat (32953) 125000))⟩,
    ⟨2, 10, true, ((mkRat (152271) 200000))⟩,
    ⟨3, 0, true, ((mkRat (788043) 1000000))⟩,
    ⟨24, 3, true, ((mkRat (23861) 250000))⟩,
    ⟨4, 1, false, ((mkRat (906079) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (440321) 500000))⟩,
    ⟨7, 9, true, ((mkRat (511113) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (881559) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (974007) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (534679) 1000000))⟩,
    ⟨11, 5, false, ((mkRat (72021) 100000))⟩,
    ⟨12, 7, false, ((mkRat (256801) 500000))⟩,
    ⟨13, 13, false, ((mkRat (404373) 500000))⟩,
    ⟨14, 12, true, ((mkRat (78361) 200000))⟩,
    ⟨15, 12, false, ((mkRat (382069) 500000))⟩,
    ⟨16, 5, true, ((mkRat (145683) 500000))⟩,
    ⟨17, 7, true, ((mkRat (62219) 500000))⟩,
    ⟨18, 4, true, ((mkRat (120809) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (45573) 100000))⟩,
    ⟨20, 6, true, ((mkRat (3837) 12500))⟩,
    ⟨21, 6, false, ((mkRat (216891) 250000))⟩,
    ⟨25, 2, false, ((mkRat (400807) 1000000))⟩,
    ⟨22, 8, true, ((mkRat (880721) 1000000))⟩,
    ⟨23, 11, true, ((mkRat (708219) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (1283) 12500))⟩,
    ⟨2, 3, false, ((mkRat (131769) 500000))⟩,
    ⟨2, 10, true, ((mkRat (152319) 200000))⟩,
    ⟨3, 0, true, ((mkRat (788061) 1000000))⟩,
    ⟨24, 3, true, ((mkRat (95481) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (905997) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (220151) 250000))⟩,
    ⟨7, 9, true, ((mkRat (255653) 500000))⟩,
    ⟨8, 9, false, ((mkRat (220387) 250000))⟩,
    ⟨9, 0, false, ((mkRat (486951) 500000))⟩,
    ⟨10, 4, false, ((mkRat (534667) 1000000))⟩,
    ⟨11, 5, false, ((mkRat (720183) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (128389) 250000))⟩,
    ⟨13, 13, false, ((mkRat (808727) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (391917) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (764087) 1000000))⟩,
    ⟨16, 5, true, ((mkRat (291399) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (62253) 500000))⟩,
    ⟨18, 4, true, ((mkRat (120823) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (455817) 1000000))⟩,
    ⟨20, 6, true, ((mkRat (306971) 1000000))⟩,
    ⟨21, 6, false, ((mkRat (216877) 250000))⟩,
    ⟨25, 2, false, ((mkRat (400783) 1000000))⟩,
    ⟨22, 8, true, ((mkRat (27531) 31250))⟩,
    ⟨23, 11, true, ((mkRat (88543) 125000))⟩],
    [((mkRat (788061) 1000000), (mkRat (486951) 500000)), ((mkRat (320531) 1000000), (mkRat (905997) 1000000)), ((mkRat (1283) 12500), (mkRat (400783) 1000000)), ((mkRat (95481) 1000000), (mkRat (131769) 500000)), ((mkRat (120823) 1000000), (mkRat (534667) 1000000)), ((mkRat (291399) 1000000), (mkRat (720183) 1000000)), ((mkRat (306971) 1000000), (mkRat (216877) 250000)), ((mkRat (62253) 500000), (mkRat (128389) 250000)), ((mkRat (27531) 31250), 1), ((mkRat (255653) 500000), (mkRat (220387) 250000)), ((mkRat (152319) 200000), (mkRat (220151) 250000)), ((mkRat (88543) 125000), 1), ((mkRat (391917) 1000000), (mkRat (764087) 1000000)), ((mkRat (455817) 1000000), (mkRat (808727) 1000000))]⟩⟩

def bittt_node_rmpppmmmmppppmEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-149583919879) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-21453684859) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-89393351937) 500000000000)),
    .box (1, 2, 9) true ((mkRat (87694705611) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (88171790609) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-9073496171) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-87476621) 50000000000)),
    .box (1, 6, 8) true ((mkRat (-60111761203) 500000000000)),
    .box (1, 8, 9) false ((mkRat (79109285643) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (25453387589) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (10701298933) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-66971725813) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (4428373653) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-5171768403) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-2411075073) 500000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 5), [], 6, ((4, 5, 6), true)⟩ false ((mkRat (244206099469) 1000000000000)),
    .capacity ⟨(1, 4, 9), [], 6, ((1, 6, 9), true)⟩ false ((mkRat (49899750793) 200000000000)),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)], ⟨[(.floor (0, 1, 3) false, ((mkRat (788061) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 9) false, ((mkRat (308854502937) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (447189224873) 500000000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (88853221767) 250000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (441176145147) 500000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (486951) 500000))),
    (.cap (0, 1, 4) false .box, ((mkRat (64165046319) 250000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (486951) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (107202749601) 125000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (905997) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (12377497877) 12500000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (8847271591) 12500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (618064829) 781250000))),
    (.cap (0, 4, 7) false .box, ((mkRat (475589995907) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (101621325817) 125000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (194727) 250000))),
    (.cap (3, 4, 8) false .box, ((mkRat (8806724691) 12500000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [39, 25, 14], ⟨areaIndex (0, 1, 9), false, ((mkRat (335811) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [45, 33, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (626971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [5, 1, 9, 0, 41], ⟨areaIndex (0, 1, 5), true, ((mkRat (50109) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [15, 50, 16, 0, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (459) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 9⟩), [19, 1, 22, 0, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (122001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [52, 5, 51, 4, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (14033) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [30, 0, 51, 6, 42], ⟨areaIndex (1, 3, 6), true, ((mkRat (59313) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [53, 6, 30, 4, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (135957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [29, 1, 22, 4, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (7323) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [28, 10, 32, 4, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (29101) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [31, 10, 32, 8, 47], ⟨areaIndex (0, 7, 8), true, ((mkRat (138523) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [15, 9, 26, 1, 16, 4, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (29817) 200000))⟩⟩,
    ⟨.relation (.six 1 9 0 4 7 8), [32, 2, 58, 22, 10, 24, 44], ⟨areaIndex (1, 8, 9), true, ((mkRat (27899) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [58, 29, 34, 4, 14, 28, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (43293) 250000))⟩⟩,
    ⟨.relation (.six 3 7 0 1 8 9), [60, 7, 14, 18, 2, 31, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (2001) 20000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 7 9), [24, 10, 61, 21, 2, 32, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (112301) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 34, 21, 61, 10, 24, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (2603) 25000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 34, 28, 14, 7, 63, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (29533) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [54, 6, 36], ⟨areaIndex (0, 1, 6), false, ((mkRat (190569) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [57, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (372417) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [29, 62, 64], ⟨areaIndex (3, 4, 7), true, ((mkRat (29717) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [36, 59, 5, 50, 11, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (1898) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [66, 23, 12, 50, 4, 56, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (28721) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [38, 24, 61, 2, 10, 21, 32], ⟨areaIndex (4, 8, 9), true, ((mkRat (15039) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 70, 9, 5, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (83429) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [72, 30, 12, 6, 0, 59], ⟨areaIndex (1, 3, 6), true, ((mkRat (130581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [72, 30, 12, 6, 4, 70], ⟨areaIndex (3, 4, 6), true, ((mkRat (78319) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [45, 71, 14, 11, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (569581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 71, 14, 11, 7, 68, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (150763) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [36, 73, 6], ⟨areaIndex (0, 1, 6), false, ((mkRat (750321) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [69, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (19217) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [27, 17, 73], ⟨areaIndex (1, 2, 3), true, ((mkRat (316581) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 76, 64], ⟨areaIndex (3, 4, 7), true, ((mkRat (347883) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 65, 71], ⟨areaIndex (3, 4, 8), true, ((mkRat (78211) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [29, 1, 22, 4, 75], ⟨areaIndex (1, 3, 4), true, ((mkRat (161217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [31, 10, 32, 67, 47], ⟨areaIndex (0, 7, 8), true, ((mkRat (4399) 31250))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [79, 9, 26, 1, 16, 4, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (152943) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [83, 29, 34, 4, 14, 80, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (182561) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [82, 12, 4, 23, 1, 30, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (109681) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 34, 21, 85, 10, 24, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (52569) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 34, 80, 14, 7, 71, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (41393) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [80, 4, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (291081) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [81, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (236231) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [86, 9, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (295681) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [29, 76, 87], ⟨areaIndex (3, 4, 7), true, ((mkRat (348901) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 88, 71], ⟨areaIndex (3, 4, 8), true, ((mkRat (204481) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [36, 84, 5, 50, 78, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (3167) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [77, 23, 12, 50, 4, 82, 74], ⟨areaIndex (3, 4, 5), true, ((mkRat (124323) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 95, 9, 5, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (324277) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [96, 30, 12, 6, 0, 84], ⟨areaIndex (1, 3, 6), true, ((mkRat (16867) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [96, 30, 12, 6, 4, 95], ⟨areaIndex (3, 4, 6), true, ((mkRat (32781) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 71, 14, 78, 89, 92, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (39729) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [36, 97, 6], ⟨areaIndex (0, 1, 6), false, ((mkRat (372983) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [94, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (7817) 25000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [27, 17, 97], ⟨areaIndex (1, 2, 3), true, ((mkRat (40117) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 99, 87], ⟨areaIndex (3, 4, 7), true, ((mkRat (178527) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [31, 10, 32, 90, 47], ⟨areaIndex (0, 7, 8), true, ((mkRat (76987) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [102, 9, 26, 1, 16, 4, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (15339) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [104, 29, 34, 4, 14, 103, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (37103) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 34, 21, 106, 10, 24, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (52729) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 34, 103, 14, 89, 71, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (168379) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [103, 4, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (75063) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [93, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (490369) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [29, 99, 107], ⟨areaIndex (3, 4, 7), true, ((mkRat (178687) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 108, 71], ⟨areaIndex (3, 4, 8), true, ((mkRat (411769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [36, 105, 5, 50, 101, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (127599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [100, 23, 12, 50, 4, 82, 98], ⟨areaIndex (3, 4, 5), true, ((mkRat (252981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 114, 9, 5, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (644219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [115, 30, 12, 6, 0, 105], ⟨areaIndex (1, 3, 6), true, ((mkRat (33977) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [115, 30, 12, 6, 4, 114], ⟨areaIndex (3, 4, 6), true, ((mkRat (165633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 71, 14, 101, 109, 111, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (80791) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [36, 116, 6], ⟨areaIndex (0, 1, 6), false, ((mkRat (372497) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [113, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (313599) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [27, 17, 116], ⟨areaIndex (1, 2, 3), true, ((mkRat (80477) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 118, 107], ⟨areaIndex (3, 4, 7), true, ((mkRat (9001) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [31, 10, 32, 110, 47], ⟨areaIndex (0, 7, 8), true, ((mkRat (78169) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [121, 9, 26, 1, 16, 4, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (15349) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [123, 29, 34, 4, 14, 122, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (186221) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 34, 21, 125, 10, 24, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (21107) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 34, 122, 14, 109, 71, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (170121) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [122, 4, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (151619) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [112, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (61647) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [29, 118, 126], ⟨areaIndex (3, 4, 7), true, ((mkRat (360117) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 127, 71], ⟨areaIndex (3, 4, 8), true, ((mkRat (413511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [36, 124, 5, 50, 120, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (127767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [119, 23, 12, 50, 4, 82, 117], ⟨areaIndex (3, 4, 5), true, ((mkRat (253333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 133, 9, 5, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (643867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [41, 117, 91, 6, 36, 37], ⟨areaIndex (0, 1, 6), false, ((mkRat (46477) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [134, 30, 12, 6, 0, 124], ⟨areaIndex (1, 3, 6), true, ((mkRat (135997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [134, 30, 12, 6, 4, 133], ⟨areaIndex (3, 4, 6), true, ((mkRat (6631) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 71, 14, 120, 128, 130, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (10153) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [132, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (313767) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [27, 17, 136], ⟨areaIndex (1, 2, 3), true, ((mkRat (321997) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 138, 126], ⟨areaIndex (3, 4, 7), true, ((mkRat (360983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [31, 10, 32, 129, 47], ⟨areaIndex (0, 7, 8), true, ((mkRat (39177) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [140, 9, 26, 1, 16, 4, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (153499) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [142, 29, 34, 4, 14, 141, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (37279) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 34, 21, 144, 10, 24, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (52777) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 34, 141, 14, 128, 71, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (34137) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [141, 4, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (304181) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [131, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (247459) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [29, 138, 145], ⟨areaIndex (3, 4, 7), true, ((mkRat (180501) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 146, 71], ⟨areaIndex (3, 4, 8), true, ((mkRat (16563) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [36, 143, 5, 50, 139, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (25559) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [135, 23, 12, 50, 4, 82, 137], ⟨areaIndex (3, 4, 5), true, ((mkRat (253521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 152, 9, 5, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (643679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [41, 137, 91, 6, 36, 37], ⟨areaIndex (0, 1, 6), false, ((mkRat (185873) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [153, 30, 12, 6, 0, 143], ⟨areaIndex (1, 3, 6), true, ((mkRat (68019) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [153, 30, 12, 6, 4, 152], ⟨areaIndex (3, 4, 6), true, ((mkRat (3317) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 71, 14, 139, 147, 149, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (40681) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [151, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (62759) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [27, 17, 155], ⟨areaIndex (1, 2, 3), true, ((mkRat (161019) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 157, 145], ⟨areaIndex (3, 4, 7), true, ((mkRat (180639) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [31, 10, 32, 148, 47], ⟨areaIndex (0, 7, 8), true, ((mkRat (78469) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [159, 9, 26, 1, 16, 4, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (153503) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [161, 29, 34, 4, 14, 160, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (5827) 31250))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 34, 21, 163, 10, 24, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (105561) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [160, 4, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (76119) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [150, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (247741) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [29, 157, 164], ⟨areaIndex (3, 4, 7), true, ((mkRat (72257) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [36, 162, 5, 50, 158, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (639) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [154, 23, 12, 50, 4, 82, 156], ⟨areaIndex (3, 4, 5), true, ((mkRat (253549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 169, 9, 5, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (643651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [170, 30, 12, 6, 0, 162], ⟨areaIndex (1, 3, 6), true, ((mkRat (34011) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 71, 14, 158, 165, 167, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (162811) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [168, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (1569) 5000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [27, 17, 171], ⟨areaIndex (1, 2, 3), true, ((mkRat (80511) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 172, 164], ⟨areaIndex (3, 4, 7), true, ((mkRat (90343) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [31, 10, 32, 166, 47], ⟨areaIndex (0, 7, 8), true, ((mkRat (157013) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [174, 9, 26, 1, 16, 4, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (4797) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [176, 29, 34, 4, 14, 175, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (93243) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 34, 21, 178, 10, 24, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (26391) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 34, 175, 14, 165, 71, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (170919) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [175, 4, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (30457) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [29, 172, 179], ⟨areaIndex (3, 4, 7), true, ((mkRat (2891) 8000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 180, 71], ⟨areaIndex (3, 4, 8), true, ((mkRat (414309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [36, 177, 5, 50, 173, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (127801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 71, 14, 173, 181, 182, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (81419) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [184, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (313801) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 185, 179], ⟨areaIndex (3, 4, 7), true, ((mkRat (180701) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [187, 4, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (1523) 5000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [183, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (123929) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [36, 177, 5, 50, 186, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (63901) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 71, 14, 186, 188, 187, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (162847) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [190, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (156901) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 191, 179], ⟨areaIndex (3, 4, 7), true, ((mkRat (361411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [31, 10, 32, 189, 47], ⟨areaIndex (0, 7, 8), true, ((mkRat (39261) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [194, 29, 34, 4, 14, 193, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (37299) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 34, 21, 195, 10, 24, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (21113) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [193, 4, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (304609) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [29, 191, 196], ⟨areaIndex (3, 4, 7), true, ((mkRat (90353) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 71, 14, 192, 197, 198, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (3257) 20000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 199, 196], ⟨areaIndex (3, 4, 7), true, ((mkRat (72283) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [200, 4, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (304613) 1000000))⟩⟩]⟩, .unit ⟨[.physical ⟨.top .budgetP, [((mkRat (-279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8, 9])]⟩,
    .endpoint 8 false,
    .physical ⟨.top .budgetQ, [((mkRat (-279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10, 11])]⟩,
    .physical ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    .endpoint 0 true,
    .endpoint 8 true,
    .endpoint 12 false,
    .physical ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    .endpoint 10 false,
    .physical ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    .endpoint 1 false,
    .endpoint 2 false,
    .endpoint 3 false,
    .endpoint 4 true,
    .physical ⟨.endpoint 201 (0, 3, 7) true, [((mkRat (-304613) 1000000), []), (-1, [2, 8]), (1, [9])]⟩,
    .physical ⟨.endpoint 43 (0, 3, 7) true, [((mkRat (618064829) 781250000), []), (1, [2, 8]), (-1, [9])]⟩,
    .physical ⟨.endpoint 9 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    .endpoint 2 true,
    .endpoint 11 false,
    .physical ⟨.endpoint 10 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    .physical ⟨.endpoint 16 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    .endpoint 0 false,
    .endpoint 1 true,
    .endpoint 10 true,
    .physical ⟨.endpoint 46 (1, 3, 7) true, [((mkRat (194727) 250000), []), (1, [0]), (-1, [0, 8]), (1, [2, 8]), (-1, [9])]⟩,
    .physical ⟨.endpoint 20 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    .endpoint 11 true,
    .physical ⟨.endpoint 21 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    .endpoint 3 true,
    .physical ⟨.endpoint 26 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    .physical ⟨.endpoint 29 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    .physical ⟨.endpoint 31 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    .physical ⟨.endpoint 32 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    .endpoint 12 true,
    .physical ⟨.endpoint 34 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    .physical ⟨.relation (.quad (0, 3, 8, 1) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    .physical ⟨.relation (.quad (0, 2, 3, 5) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 4]), (1, [5])]⟩,
    .physical ⟨.relation (.quad (1, 5, 2, 3) [6] false), [((mkRat (-449) 1000), []), (1, [0]), (-1, [0, 4]), (1, [1, 2]), (-1, [1, 5])]⟩,
    .physical ⟨.relation (.quad (1, 3, 7, 8) [9] false), [((mkRat (-449) 1000), []), (-1, [0]), (1, [0, 10]), (-1, [2, 8]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    .physical ⟨.relation (.quad (3, 7, 8, 4) [9] true), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    .endpoint 5 false,
    .endpoint 9 true,
    .endpoint 9 false,
    .endpoint 13 false,
    .envelope ⟨[⟨1, (0, 1, 8), (0, 4, 8), false, false, 39, 10⟩], [((mkRat (-897) 1000), [.area (0, 1, 8) false]), ((mkRat (897) 1000), [.area (0, 1, 4) false])], some (.supportQuad (0, 8, 4, 1) [5, 9] true 2)⟩,
    .envelope ⟨[⟨1, (0, 4, 8), (0, 1, 8), false, false, 10, 39⟩], [((mkRat (-897) 1000), [.area (0, 4, 8) false]), ((mkRat (897) 1000), [.area (1, 4, 8) false])], some (.supportQuad (8, 0, 1, 4) [5, 9] false 2)⟩], [(1, [0, 1]), (3, [2, 1]), (937, [3]), (168, [3, 4]), (143, [3, 5]), (127, [3, 6]), (5, [7, 8]), (15, [9, 4]), (73, [9, 10]), (92, [9, 11]), (1, [9, 12]), (66, [9, 13]), (11, [9, 8]), (118, [14, 1]), (13, [15, 8]), (17, [16, 4]), (15, [16, 17]), (50, [16, 18]), (216, [19, 4]), (79, [19, 18]), (4, [20, 21]), (20, [20, 22]), (31, [20, 11]), (1, [20, 23]), (123, [24, 8]), (56, [25]), (238, [25, 26]), (20, [27, 28]), (27, [27, 18]), (74, [29]), (5, [29, 4]), (78, [29, 22]), (64, [29, 17]), (41, [30, 5]), (41, [30, 8]), (23, [31, 5]), (36, [31, 23]), (26, [32, 4]), (42, [32, 28]), (33, [32, 8]), (127, [32, 33]), (211, [34]), (57, [34, 12]), (41, [34, 5]), (3, [35, 1]), (16, [36, 22]), (21, [37, 10]), (33, [37, 17]), (1, [37, 8]), (28, [38, 1]), (36, [39, 1]), (1, [21, 21, 28]), (2, [21, 22, 22]), (6, [4, 11, 1]), (6, [4, 17, 8]), (1, [4, 12, 12]), (1, [4, 12, 40]), (1, [21, 12, 1]), (2, [21, 28, 41]), (1, [4, 28, 8]), (3, [21, 28, 26]), (7, [4, 1, 41]), (2, [4, 1, 23]), (1, [4, 1, 26]), (9, [4, 42, 8]), (1, [4, 8, 18]), (2, [10, 10, 40]), (1, [10, 17, 17]), (17, [10, 17, 40]), (2, [10, 17, 8]), (1, [17, 12, 40]), (2, [17, 12, 8]), (1, [17, 5, 1]), (1, [17, 23, 8]), (2, [28, 28, 42]), (8, [12, 40, 18]), (2, [28, 42, 8]), (3, [12, 18, 18]), (6, [5, 1, 41]), (2, [5, 1, 43]), (6, [5, 42, 8]), (2, [1, 8, 43]), (1000, [44]), (34, [44, 5]), (253, [45, 26]), (44, [45, 23]), (73, [44, 12]), (38, [44, 21])]⟩⟩

def bittt_node_rmpppmmmmppppmStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (310337) 1000000), (mkRat (976229) 1000000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (3877) 12500)), ((mkRat (15001) 125000), (mkRat (599717) 1000000)), ((mkRat (4538) 15625), (mkRat (390903) 500000)), ((mkRat (150231) 500000), (mkRat (907) 1000)), ((mkRat (121623) 1000000), (mkRat (589537) 1000000)), ((mkRat (797251) 1000000), 1), ((mkRat (467733) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (440903) 500000)), ((mkRat (121133) 200000), 1), ((mkRat (345839) 1000000), (mkRat (799961) 1000000)), ((mkRat (49653) 125000), (mkRat (864609) 1000000))]

def bittt_node_rmpppmmmmppppmStage0Facts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmpppmmmmppppmStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmppppmStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmppppmStage0Facts1 : List SFact := bittt_node_rmpppmmmmppppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppmStage0Facts0
theorem bittt_node_rmpppmmmmppppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts0 bittt_node_rmpppmmmmppppmStage0SignData1 = some bittt_node_rmpppmmmmppppmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmppppmStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmppppmStage0Facts2 : List SFact := bittt_node_rmpppmmmmppppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppmStage0Facts1
theorem bittt_node_rmpppmmmmppppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts1 bittt_node_rmpppmmmmppppmStage0SignData2 = some bittt_node_rmpppmmmmppppmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmppppmStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmppppmStage0Facts3 : List SFact := bittt_node_rmpppmmmmppppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppmStage0Facts2
theorem bittt_node_rmpppmmmmppppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts2 bittt_node_rmpppmmmmppppmStage0SignData3 = some bittt_node_rmpppmmmmppppmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmppppmStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmppppmStage0Facts4 : List SFact := bittt_node_rmpppmmmmppppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppmStage0Facts3
theorem bittt_node_rmpppmmmmppppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts3 bittt_node_rmpppmmmmppppmStage0SignData4 = some bittt_node_rmpppmmmmppppmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmppppmStage0.signs.drop 32).take 7
def bittt_node_rmpppmmmmppppmStage0Facts5 : List SFact := bittt_node_rmpppmmmmppppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppmStage0Facts4
theorem bittt_node_rmpppmmmmppppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts4 bittt_node_rmpppmmmmppppmStage0SignData5 = some bittt_node_rmpppmmmmppppmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts0 bittt_node_rmpppmmmmppppmStage0.signs = some bittt_node_rmpppmmmmppppmStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmppppmStage0SignData1 ++ (bittt_node_rmpppmmmmppppmStage0SignData2 ++ (bittt_node_rmpppmmmmppppmStage0SignData3 ++ (bittt_node_rmpppmmmmppppmStage0SignData4 ++ (bittt_node_rmpppmmmmppppmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmppppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts0 steps = some bittt_node_rmpppmmmmppppmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmppppmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmppppmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmppppmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmppppmStage0Signs4_checked (bittt_node_rmpppmmmmppppmStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmppppmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage0.area.seeds (48,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Seeds_checked : bittt_node_rmpppmmmmppppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppppmStage0Seeds0_checked, bittt_node_rmpppmmmmppppmStage0Seeds1_checked, bittt_node_rmpppmmmmppppmStage0Seeds2_checked, bittt_node_rmpppmmmmppppmStage0Seeds3_checked, bittt_node_rmpppmmmmppppmStage0Seeds4_checked, bittt_node_rmpppmmmmppppmStage0Seeds5_checked, bittt_node_rmpppmmmmppppmStage0Seeds6_checked]

def bittt_node_rmpppmmmmppppmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (310337) 1000000))⟩,
    ⟨34, true, ((mkRat (2480602627) 2834375000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (976229) 1000000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (3877) 12500))⟩,
    ⟨17, false, (1)⟩,
    ⟨18, false, ((mkRat (440903) 500000))⟩,
    ⟨24, false, ((mkRat (976229) 1000000))⟩,
    ⟨34, false, ((mkRat (30973139) 31250000))⟩,
    ⟨35, false, ((mkRat (6018543421) 7812500000))⟩,
    ⟨37, false, ((mkRat (25192365023) 31250000000))⟩,
    ⟨47, false, ((mkRat (956500831) 1000000000))⟩,
    ⟨48, false, ((mkRat (165095831) 200000000))⟩,
    ⟨124, false, ((mkRat (256988557) 500000000))⟩,
    ⟨348, false, ((mkRat (11150956019) 15625000000))⟩,
    ⟨345, false, ((mkRat (619141) 1000000))⟩,
    ⟨49, false, ((mkRat (15987) 25000))⟩,
    ⟨25, true, ((mkRat (24021) 250000))⟩,
    ⟨38, true, ((mkRat (11501) 40000))⟩,
    ⟨136, true, ((mkRat (95007) 1000000))⟩,
    ⟨134, true, ((mkRat (140803) 1000000))⟩,
    ⟨348, true, ((mkRat (11501) 40000))⟩,
    ⟨78, true, ((mkRat (63953) 500000))⟩,
    ⟨135, true, ((mkRat (136531) 1000000))⟩,
    ⟨158, true, ((mkRat (149557) 1000000))⟩,
    ⟨489, true, ((mkRat (49569) 500000))⟩,
    ⟨245, true, ((mkRat (30217) 250000))⟩,
    ⟨79, true, ((mkRat (83537) 500000))⟩,
    ⟨379, true, ((mkRat (24093) 250000))⟩,
    ⟨489, true, ((mkRat (53013) 500000))⟩,
    ⟨479, true, ((mkRat (100621) 1000000))⟩,
    ⟨389, true, ((mkRat (143147) 1000000))⟩,
    ⟨38, true, ((mkRat (33723) 100000))⟩,
    ⟨123, true, ((mkRat (281007) 1000000))⟩,
    ⟨347, true, ((mkRat (289993) 1000000))⟩,
    ⟨234, true, ((mkRat (139823) 1000000))⟩,
    ⟨345, true, ((mkRat (209973) 1000000))⟩,
    ⟨459, true, ((mkRat (59197) 500000))⟩,
    ⟨489, true, ((mkRat (148893) 1000000))⟩,
    ⟨35, false, ((mkRat (86021) 125000))⟩,
    ⟨136, true, ((mkRat (112239) 1000000))⟩,
    ⟨346, true, ((mkRat (146649) 1000000))⟩,
    ⟨19, false, ((mkRat (658351) 1000000))⟩,
    ⟨49, false, ((mkRat (583587) 1000000))⟩,
    ⟨379, true, ((mkRat (74371) 500000))⟩,
    ⟨159, true, ((mkRat (27363) 250000))⟩,
    ⟨16, false, ((mkRat (794761) 1000000))⟩,
    ⟨15, false, ((mkRat (455899) 1000000))⟩,
    ⟨49, true, ((mkRat (152197) 500000))⟩,
    ⟨123, true, ((mkRat (298239) 1000000))⟩,
    ⟨347, true, ((mkRat (342363) 1000000))⟩,
    ⟨348, true, ((mkRat (4813) 12500))⟩,
    ⟨134, true, ((mkRat (154289) 1000000))⟩,
    ⟨25, true, ((mkRat (48187) 500000))⟩,
    ⟨78, true, ((mkRat (134383) 1000000))⟩,
    ⟨135, true, ((mkRat (34591) 250000))⟩,
    ⟨245, true, ((mkRat (3819) 31250))⟩,
    ⟨79, true, ((mkRat (7047) 40000))⟩,
    ⟨456, true, ((mkRat (10439) 100000))⟩,
    ⟨479, true, ((mkRat (101581) 1000000))⟩,
    ⟨389, true, ((mkRat (161811) 1000000))⟩,
    ⟨38, true, ((mkRat (86949) 200000))⟩,
    ⟨39, true, ((mkRat (192299) 500000))⟩,
    ⟨46, true, ((mkRat (29039) 100000))⟩,
    ⟨347, true, ((mkRat (343323) 1000000))⟩,
    ⟨348, true, ((mkRat (50463) 125000))⟩,
    ⟨459, true, ((mkRat (122249) 1000000))⟩,
    ⟨345, true, ((mkRat (232793) 1000000))⟩,
    ⟨35, false, ((mkRat (166337) 250000))⟩,
    ⟨16, false, ((mkRat (196043) 250000))⟩,
    ⟨136, true, ((mkRat (14543) 125000))⟩,
    ⟨346, true, ((mkRat (154869) 1000000))⟩,
    ⟨379, true, ((mkRat (619) 4000))⟩,
    ⟨49, true, ((mkRat (308249) 1000000))⟩,
    ⟨123, true, ((mkRat (37793) 125000))⟩,
    ⟨347, true, ((mkRat (349331) 1000000))⟩,
    ⟨25, true, ((mkRat (96977) 1000000))⟩,
    ⟨78, true, ((mkRat (147091) 1000000))⟩,
    ⟨135, true, ((mkRat (27751) 200000))⟩,
    ⟨245, true, ((mkRat (122301) 1000000))⟩,
    ⟨79, true, ((mkRat (178739) 1000000))⟩,
    ⟨479, true, ((mkRat (25463) 250000))⟩,
    ⟨389, true, ((mkRat (162489) 1000000))⟩,
    ⟨38, true, ((mkRat (453409) 1000000))⟩,
    ⟨347, true, ((mkRat (174801) 500000))⟩,
    ⟨348, true, ((mkRat (202191) 500000))⟩,
    ⟨459, true, ((mkRat (61433) 500000))⟩,
    ⟨345, true, ((mkRat (239853) 1000000))⟩,
    ⟨35, false, ((mkRat (41143) 62500))⟩,
    ⟨16, false, ((mkRat (779019) 1000000))⟩,
    ⟨136, true, ((mkRat (117647) 1000000))⟩,
    ⟨346, true, ((mkRat (157527) 1000000))⟩,
    ⟨379, true, ((mkRat (77729) 500000))⟩,
    ⟨49, true, ((mkRat (154433) 500000))⟩,
    ⟨123, true, ((mkRat (303647) 1000000))⟩,
    ⟨347, true, ((mkRat (35031) 100000))⟩,
    ⟨25, true, ((mkRat (97019) 1000000))⟩,
    ⟨78, true, ((mkRat (149523) 1000000))⟩,
    ⟨135, true, ((mkRat (138879) 1000000))⟩,
    ⟨245, true, ((mkRat (30577) 250000))⟩,
    ⟨79, true, ((mkRat (11199) 62500))⟩,
    ⟨479, true, ((mkRat (50949) 500000))⟩,
    ⟨389, true, ((mkRat (20323) 125000))⟩,
    ⟨38, true, ((mkRat (454087) 1000000))⟩,
    ⟨347, true, ((mkRat (87589) 250000))⟩,
    ⟨348, true, ((mkRat (404477) 1000000))⟩,
    ⟨459, true, ((mkRat (122979) 1000000))⟩,
    ⟨345, true, ((mkRat (7523) 31250))⟩,
    ⟨35, false, ((mkRat (131481) 200000))⟩,
    ⟨16, false, ((mkRat (776337) 1000000))⟩,
    ⟨136, true, ((mkRat (117823) 1000000))⟩,
    ⟨346, true, ((mkRat (19733) 125000))⟩,
    ⟨469, true, ((mkRat (63889) 500000))⟩,
    ⟨379, true, ((mkRat (155543) 1000000))⟩,
    ⟨49, true, ((mkRat (308979) 1000000))⟩,
    ⟨123, true, ((mkRat (303823) 1000000))⟩,
    ⟨347, true, ((mkRat (350441) 1000000))⟩,
    ⟨25, true, ((mkRat (97023) 1000000))⟩,
    ⟨78, true, ((mkRat (149611) 1000000))⟩,
    ⟨135, true, ((mkRat (8681) 62500))⟩,
    ⟨79, true, ((mkRat (44803) 250000))⟩,
    ⟨479, true, ((mkRat (101901) 1000000))⟩,
    ⟨389, true, ((mkRat (162597) 1000000))⟩,
    ⟨24, true, ((mkRat (312331) 1000000))⟩,
    ⟨38, true, ((mkRat (227091) 500000))⟩,
    ⟨347, true, ((mkRat (87611) 250000))⟩,
    ⟨348, true, ((mkRat (40449) 100000))⟩,
    ⟨345, true, ((mkRat (9643) 40000))⟩,
    ⟨459, true, ((mkRat (123039) 1000000))⟩,
    ⟨35, false, ((mkRat (328533) 500000))⟩,
    ⟨16, false, ((mkRat (775997) 1000000))⟩,
    ⟨136, true, ((mkRat (58943) 500000))⟩,
    ⟨346, true, ((mkRat (157993) 1000000))⟩,
    ⟨469, true, ((mkRat (6391) 50000))⟩,
    ⟨689, true, ((mkRat (25257) 250000))⟩,
    ⟨379, true, ((mkRat (155553) 1000000))⟩,
    ⟨49, true, ((mkRat (309039) 1000000))⟩,
    ⟨123, true, ((mkRat (151943) 500000))⟩,
    ⟨347, true, ((mkRat (175227) 500000))⟩,
    ⟨78, true, ((mkRat (18703) 125000))⟩,
    ⟨135, true, ((mkRat (69451) 500000))⟩,
    ⟨158, true, ((mkRat (177829) 1000000))⟩,
    ⟨79, true, ((mkRat (35843) 200000))⟩,
    ⟨479, true, ((mkRat (50951) 500000))⟩,
    ⟨389, true, ((mkRat (81299) 500000))⟩,
    ⟨38, true, ((mkRat (90839) 200000))⟩,
    ⟨347, true, ((mkRat (70091) 200000))⟩,
    ⟨348, true, ((mkRat (404491) 1000000))⟩,
    ⟨345, true, ((mkRat (241129) 1000000))⟩,
    ⟨459, true, ((mkRat (15383) 125000))⟩,
    ⟨35, false, ((mkRat (164253) 250000))⟩,
    ⟨16, false, ((mkRat (775867) 1000000))⟩,
    ⟨346, true, ((mkRat (79007) 500000))⟩,
    ⟨469, true, ((mkRat (25567) 200000))⟩,
    ⟨379, true, ((mkRat (77777) 500000))⟩,
    ⟨159, true, ((mkRat (113631) 1000000))⟩,
    ⟨15, false, ((mkRat (11293) 25000))⟩,
    ⟨49, true, ((mkRat (38633) 125000))⟩,
    ⟨347, true, ((mkRat (43807) 125000))⟩,
    ⟨139, true, ((mkRat (7337) 50000))⟩,
    ⟨137, true, ((mkRat (197647) 500000))⟩,
    ⟨345, true, ((mkRat (120573) 500000))⟩,
    ⟨459, true, ((mkRat (61537) 500000))⟩,
    ⟨35, false, ((mkRat (131399) 200000))⟩,
    ⟨16, false, ((mkRat (155169) 200000))⟩,
    ⟨346, true, ((mkRat (7901) 50000))⟩,
    ⟨469, true, ((mkRat (127841) 1000000))⟩,
    ⟨49, true, ((mkRat (154537) 500000))⟩,
    ⟨345, true, ((mkRat (241149) 1000000))⟩,
    ⟨459, true, ((mkRat (123077) 1000000))⟩,
    ⟨35, false, ((mkRat (20531) 31250))⟩,
    ⟨458, true, ((mkRat (206807) 1000000))⟩,
    ⟨16, false, ((mkRat (775839) 1000000))⟩,
    ⟨346, true, ((mkRat (158021) 1000000))⟩,
    ⟨49, true, ((mkRat (309077) 1000000))⟩,
    ⟨345, true, ((mkRat (4823) 20000))⟩,
    ⟨35, false, ((mkRat (656991) 1000000))⟩,
    ⟨346, true, ((mkRat (79011) 500000))⟩,
    ⟨469, true, ((mkRat (31961) 250000))⟩,
    ⟨46, false, ((mkRat (740119) 1000000))⟩,
    ⟨468, true, ((mkRat (75553) 200000))⟩]
theorem bittt_node_rmpppmmmmppppmStage0Records_eq : bittt_node_rmpppmmmmppppmStage0Records = bittt_node_rmpppmmmmppppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmppppmStage0Area0_checked :
    bittt_node_rmpppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Area1_checked :
    bittt_node_rmpppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Area2_checked :
    bittt_node_rmpppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Area3_checked :
    bittt_node_rmpppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Area4_checked :
    bittt_node_rmpppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Area5_checked :
    bittt_node_rmpppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Area6_checked :
    bittt_node_rmpppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Area7_checked :
    bittt_node_rmpppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Area8_checked :
    bittt_node_rmpppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Area9_checked :
    bittt_node_rmpppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Area10_checked :
    bittt_node_rmpppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Area11_checked :
    bittt_node_rmpppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Area12_checked :
    bittt_node_rmpppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Area13_checked :
    bittt_node_rmpppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records (156,10) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Area_checked :
    bittt_node_rmpppmmmmppppmStage0.area.check .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmppppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 10)] bittt_node_rmpppmmmmppppmStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmppppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppppmStage0Area0_checked, bittt_node_rmpppmmmmppppmStage0Area1_checked, bittt_node_rmpppmmmmppppmStage0Area2_checked, bittt_node_rmpppmmmmppppmStage0Area3_checked, bittt_node_rmpppmmmmppppmStage0Area4_checked, bittt_node_rmpppmmmmppppmStage0Area5_checked, bittt_node_rmpppmmmmppppmStage0Area6_checked, bittt_node_rmpppmmmmppppmStage0Area7_checked, bittt_node_rmpppmmmmppppmStage0Area8_checked, bittt_node_rmpppmmmmppppmStage0Area9_checked, bittt_node_rmpppmmmmppppmStage0Area10_checked, bittt_node_rmpppmmmmppppmStage0Area11_checked, bittt_node_rmpppmmmmppppmStage0Area12_checked, bittt_node_rmpppmmmmppppmStage0Area13_checked]

theorem bittt_node_rmpppmmmmppppmStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Factors_checked : bittt_node_rmpppmmmmppppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppppmStage0Factors0_checked, bittt_node_rmpppmmmmppppmStage0Factors1_checked, bittt_node_rmpppmmmmppppmStage0Factors2_checked, bittt_node_rmpppmmmmppppmStage0Factors3_checked]

def bittt_node_rmpppmmmmppppmStage0CutData1 : List Cut := (bittt_node_rmpppmmmmppppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmppppmStage0CutBox1 : Box := [((mkRat (787021) 1000000), 1), ((mkRat (312331) 1000000), (mkRat (195243) 200000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310083) 1000000)), ((mkRat (15001) 125000), (mkRat (599717) 1000000)), ((mkRat (4538) 15625), (mkRat (390903) 500000)), ((mkRat (150231) 500000), (mkRat (907) 1000)), ((mkRat (121623) 1000000), (mkRat (589537) 1000000)), ((mkRat (797251) 1000000), 1), ((mkRat (467733) 1000000), (mkRat (176421) 200000)), ((mkRat (375163) 500000), (mkRat (440903) 500000)), ((mkRat (121133) 200000), 1), ((mkRat (345839) 1000000), (mkRat (799961) 1000000)), ((mkRat (49653) 125000), (mkRat (864609) 1000000))]
theorem bittt_node_rmpppmmmmppppmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0CutData1 = some bittt_node_rmpppmmmmppppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage0CutData2 : List Cut := (bittt_node_rmpppmmmmppppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmppppmStage0CutBox2 : Box := [((mkRat (787021) 1000000), 1), ((mkRat (312331) 1000000), (mkRat (195243) 200000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310083) 1000000)), ((mkRat (15001) 125000), (mkRat (599717) 1000000)), ((mkRat (4538) 15625), (mkRat (390903) 500000)), ((mkRat (150231) 500000), (mkRat (907) 1000)), ((mkRat (121623) 1000000), (mkRat (589537) 1000000)), ((mkRat (199327) 250000), 1), ((mkRat (245279) 500000), (mkRat (176421) 200000)), ((mkRat (375163) 500000), (mkRat (440903) 500000)), ((mkRat (82391) 125000), 1), ((mkRat (345839) 1000000), (mkRat (799961) 1000000)), ((mkRat (49653) 125000), (mkRat (864609) 1000000))]
theorem bittt_node_rmpppmmmmppppmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage0CutBox1 bittt_node_rmpppmmmmppppmStage0CutData2 = some bittt_node_rmpppmmmmppppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage0CutData3 : List Cut := (bittt_node_rmpppmmmmppppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmppppmStage0CutBox3 : Box := [((mkRat (787021) 1000000), 1), ((mkRat (312331) 1000000), (mkRat (195243) 200000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310083) 1000000)), ((mkRat (15001) 125000), (mkRat (286981) 500000)), ((mkRat (4538) 15625), (mkRat (751601) 1000000)), ((mkRat (150231) 500000), (mkRat (907) 1000)), ((mkRat (121623) 1000000), (mkRat (521093) 1000000)), ((mkRat (199327) 250000), 1), ((mkRat (245279) 500000), (mkRat (176421) 200000)), ((mkRat (375163) 500000), (mkRat (440903) 500000)), ((mkRat (82391) 125000), 1), ((mkRat (385021) 1000000), (mkRat (799961) 1000000)), ((mkRat (49653) 125000), (mkRat (811243) 1000000))]
theorem bittt_node_rmpppmmmmppppmStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage0CutBox2 bittt_node_rmpppmmmmppppmStage0CutData3 = some bittt_node_rmpppmmmmppppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage0CutData4 : List Cut := (bittt_node_rmpppmmmmppppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmppppmStage0CutBox4 : Box := [((mkRat (787021) 1000000), 1), ((mkRat (312331) 1000000), (mkRat (195243) 200000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310083) 1000000)), ((mkRat (15001) 125000), (mkRat (286981) 500000)), ((mkRat (4538) 15625), (mkRat (751601) 1000000)), ((mkRat (3017) 10000), (mkRat (450851) 500000)), ((mkRat (121623) 1000000), (mkRat (521093) 1000000)), ((mkRat (199327) 250000), 1), ((mkRat (245279) 500000), (mkRat (176421) 200000)), ((mkRat (375163) 500000), (mkRat (440903) 500000)), ((mkRat (82391) 125000), 1), ((mkRat (385021) 1000000), (mkRat (780819) 1000000)), ((mkRat (105319) 250000), (mkRat (811243) 1000000))]
theorem bittt_node_rmpppmmmmppppmStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage0CutBox3 bittt_node_rmpppmmmmppppmStage0CutData4 = some bittt_node_rmpppmmmmppppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage0CutData5 : List Cut := (bittt_node_rmpppmmmmppppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmppppmStage0CutBox5 : Box := [((mkRat (787021) 1000000), 1), ((mkRat (312331) 1000000), (mkRat (195243) 200000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (267057) 1000000)), ((mkRat (15001) 125000), (mkRat (286981) 500000)), ((mkRat (4538) 15625), (mkRat (751601) 1000000)), ((mkRat (3017) 10000), (mkRat (450851) 500000)), ((mkRat (121623) 1000000), (mkRat (521093) 1000000)), ((mkRat (21713) 25000), 1), ((mkRat (245279) 500000), (mkRat (176421) 200000)), ((mkRat (759401) 1000000), (mkRat (440903) 500000)), ((mkRat (175811) 250000), 1), ((mkRat (385021) 1000000), (mkRat (780819) 1000000)), ((mkRat (105319) 250000), (mkRat (811243) 1000000))]
theorem bittt_node_rmpppmmmmppppmStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage0CutBox4 bittt_node_rmpppmmmmppppmStage0CutData5 = some bittt_node_rmpppmmmmppppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage0CutData6 : List Cut := (bittt_node_rmpppmmmmppppmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmppppmStage0CutBox6 : Box := [((mkRat (787021) 1000000), (mkRat (195527) 200000)), ((mkRat (312331) 1000000), (mkRat (36657) 40000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (267057) 1000000)), ((mkRat (15001) 125000), (mkRat (10981) 20000)), ((mkRat (4538) 15625), (mkRat (737823) 1000000)), ((mkRat (3017) 10000), (mkRat (450851) 500000)), ((mkRat (121623) 1000000), (mkRat (521093) 1000000)), ((mkRat (21713) 25000), 1), ((mkRat (245279) 500000), (mkRat (176421) 200000)), ((mkRat (759401) 1000000), (mkRat (440903) 500000)), ((mkRat (175811) 250000), 1), ((mkRat (385021) 1000000), (mkRat (780819) 1000000)), ((mkRat (105319) 250000), (mkRat (811243) 1000000))]
theorem bittt_node_rmpppmmmmppppmStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage0CutBox5 bittt_node_rmpppmmmmppppmStage0CutData6 = some bittt_node_rmpppmmmmppppmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage0CutData7 : List Cut := (bittt_node_rmpppmmmmppppmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmppppmStage0CutBox7 : Box := [((mkRat (787021) 1000000), (mkRat (195527) 200000)), ((mkRat (312331) 1000000), (mkRat (36657) 40000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (267057) 1000000)), ((mkRat (15001) 125000), (mkRat (10981) 20000)), ((mkRat (4538) 15625), (mkRat (737823) 1000000)), ((mkRat (301711) 1000000), (mkRat (879281) 1000000)), ((mkRat (121741) 1000000), (mkRat (521093) 1000000)), ((mkRat (21713) 25000), 1), ((mkRat (245279) 500000), (mkRat (176421) 200000)), ((mkRat (759401) 1000000), (mkRat (440903) 500000)), ((mkRat (175811) 250000), 1), ((mkRat (385021) 1000000), (mkRat (194423) 250000)), ((mkRat (105319) 250000), (mkRat (811243) 1000000))]
theorem bittt_node_rmpppmmmmppppmStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage0CutBox6 bittt_node_rmpppmmmmppppmStage0CutData7 = some bittt_node_rmpppmmmmppppmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage0CutData8 : List Cut := (bittt_node_rmpppmmmmppppmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmppppmStage0CutBox8 : Box := [((mkRat (787021) 1000000), (mkRat (195527) 200000)), ((mkRat (312331) 1000000), (mkRat (227203) 250000)), ((mkRat (101481) 1000000), (mkRat (91249) 226750)), ((mkRat (95127) 1000000), (mkRat (267057) 1000000)), ((mkRat (15001) 125000), (mkRat (10981) 20000)), ((mkRat (4538) 15625), (mkRat (737823) 1000000)), ((mkRat (301711) 1000000), (mkRat (879281) 1000000)), ((mkRat (121741) 1000000), (mkRat (521093) 1000000)), ((mkRat (175519) 200000), 1), ((mkRat (245279) 500000), (mkRat (176421) 200000)), ((mkRat (759401) 1000000), (mkRat (176173) 200000)), ((mkRat (175811) 250000), 1), ((mkRat (385021) 1000000), (mkRat (194423) 250000)), ((mkRat (105319) 250000), (mkRat (811243) 1000000))]
theorem bittt_node_rmpppmmmmppppmStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage0CutBox7 bittt_node_rmpppmmmmppppmStage0CutData8 = some bittt_node_rmpppmmmmppppmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage0CutData9 : List Cut := (bittt_node_rmpppmmmmppppmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmppppmStage0CutBox9 : Box := [((mkRat (787021) 1000000), (mkRat (977601) 1000000)), ((mkRat (312331) 1000000), (mkRat (227203) 250000)), ((mkRat (101481) 1000000), (mkRat (91249) 226750)), ((mkRat (95127) 1000000), (mkRat (267057) 1000000)), ((mkRat (15001) 125000), (mkRat (271843) 500000)), ((mkRat (4538) 15625), (mkRat (921) 1250)), ((mkRat (301711) 1000000), (mkRat (879281) 1000000)), ((mkRat (121741) 1000000), (mkRat (521093) 1000000)), ((mkRat (175519) 200000), 1), ((mkRat (19871) 40000), (mkRat (22041) 25000)), ((mkRat (759401) 1000000), (mkRat (176173) 200000)), ((mkRat (175811) 250000), 1), ((mkRat (385021) 1000000), (mkRat (194423) 250000)), ((mkRat (105319) 250000), (mkRat (811243) 1000000))]
theorem bittt_node_rmpppmmmmppppmStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage0CutBox8 bittt_node_rmpppmmmmppppmStage0CutData9 = some bittt_node_rmpppmmmmppppmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage0CutData10 : List Cut := (bittt_node_rmpppmmmmppppmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmppppmStage0CutBox10 : Box := [((mkRat (787021) 1000000), (mkRat (977601) 1000000)), ((mkRat (312331) 1000000), (mkRat (227203) 250000)), ((mkRat (101481) 1000000), (mkRat (91249) 226750)), ((mkRat (95127) 1000000), (mkRat (267057) 1000000)), ((mkRat (15001) 125000), (mkRat (271843) 500000)), ((mkRat (4538) 15625), (mkRat (921) 1250)), ((mkRat (301711) 1000000), (mkRat (879281) 1000000)), ((mkRat (121741) 1000000), (mkRat (519223) 1000000)), ((mkRat (175519) 200000), 1), ((mkRat (19871) 40000), (mkRat (22041) 25000)), ((mkRat (759401) 1000000), (mkRat (176173) 200000)), ((mkRat (175811) 250000), 1), ((mkRat (48683) 125000), (mkRat (388071) 500000)), ((mkRat (106251) 250000), (mkRat (405253) 500000))]
theorem bittt_node_rmpppmmmmppppmStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage0CutBox9 bittt_node_rmpppmmmmppppmStage0CutData10 = some bittt_node_rmpppmmmmppppmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage0CutData11 : List Cut := (bittt_node_rmpppmmmmppppmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmppppmStage0CutBox11 : Box := [((mkRat (787021) 1000000), (mkRat (977601) 1000000)), ((mkRat (312331) 1000000), (mkRat (227203) 250000)), ((mkRat (101481) 1000000), (mkRat (91249) 226750)), ((mkRat (95127) 1000000), (mkRat (267057) 1000000)), ((mkRat (60349) 500000), (mkRat (271843) 500000)), ((mkRat (145589) 500000), (mkRat (921) 1250)), ((mkRat (302149) 1000000), (mkRat (439391) 500000)), ((mkRat (123617) 1000000), (mkRat (519223) 1000000)), ((mkRat (175519) 200000), 1), ((mkRat (19871) 40000), (mkRat (22041) 25000)), ((mkRat (759401) 1000000), (mkRat (176173) 200000)), ((mkRat (175811) 250000), 1), ((mkRat (48683) 125000), (mkRat (388071) 500000)), ((mkRat (106251) 250000), (mkRat (405253) 500000))]
theorem bittt_node_rmpppmmmmppppmStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage0CutBox10 bittt_node_rmpppmmmmppppmStage0CutData11 = some bittt_node_rmpppmmmmppppmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage0CutData12 : List Cut := (bittt_node_rmpppmmmmppppmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmppppmStage0CutBox12 : Box := [((mkRat (787021) 1000000), (mkRat (977601) 1000000)), ((mkRat (312331) 1000000), (mkRat (227203) 250000)), ((mkRat (101481) 1000000), (mkRat (401017) 1000000)), ((mkRat (95127) 1000000), (mkRat (267057) 1000000)), ((mkRat (60349) 500000), (mkRat (271843) 500000)), ((mkRat (145589) 500000), (mkRat (921) 1250)), ((mkRat (302149) 1000000), (mkRat (439391) 500000)), ((mkRat (123617) 1000000), (mkRat (519223) 1000000)), ((mkRat (878607) 1000000), 1), ((mkRat (19871) 40000), (mkRat (88163) 100000)), ((mkRat (759401) 1000000), (mkRat (440397) 500000)), ((mkRat (707553) 1000000), 1), ((mkRat (48683) 125000), (mkRat (388071) 500000)), ((mkRat (106251) 250000), (mkRat (405253) 500000))]
theorem bittt_node_rmpppmmmmppppmStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage0CutBox11 bittt_node_rmpppmmmmppppmStage0CutData12 = some bittt_node_rmpppmmmmppppmStage0CutBox12 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0.coordinate.updates = some bittt_node_rmpppmmmmppppmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmppppmStage0CutData1 ++ (bittt_node_rmpppmmmmppppmStage0CutData2 ++ (bittt_node_rmpppmmmmppppmStage0CutData3 ++ (bittt_node_rmpppmmmmppppmStage0CutData4 ++ (bittt_node_rmpppmmmmppppmStage0CutData5 ++ (bittt_node_rmpppmmmmppppmStage0CutData6 ++ (bittt_node_rmpppmmmmppppmStage0CutData7 ++ (bittt_node_rmpppmmmmppppmStage0CutData8 ++ (bittt_node_rmpppmmmmppppmStage0CutData9 ++ (bittt_node_rmpppmmmmppppmStage0CutData10 ++ (bittt_node_rmpppmmmmppppmStage0CutData11 ++ (bittt_node_rmpppmmmmppppmStage0CutData12)))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmppppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmppppmStage0CutBox12 = bittt_node_rmpppmmmmppppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage0Input updates = some bittt_node_rmpppmmmmppppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage0Cut11_checked (bittt_node_rmpppmmmmppppmStage0Cut12_checked)))))))))))))

theorem bittt_node_rmpppmmmmppppmStage0Coordinate_checked :
    bittt_node_rmpppmmmmppppmStage0.coordinate.check .bittt bittt_node_rmpppmmmmppppmStage0Input bittt_node_rmpppmmmmppppmStage0Facts5 bittt_node_rmpppmmmmppppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmppppmStage0Factors_checked bittt_node_rmpppmmmmppppmStage0Cuts_checked

theorem bittt_node_rmpppmmmmppppmStage0_checked : bittt_node_rmpppmmmmppppmStage0.check .bittt bittt_node_rmpppmmmmppppmStage0Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmppppmStage0Signs_checked bittt_node_rmpppmmmmppppmStage0Area_checked (bittt_node_rmpppmmmmppppmStage0Records_eq ▸ bittt_node_rmpppmmmmppppmStage0Coordinate_checked)

def bittt_node_rmpppmmmmppppmStage1Input : Box := [((mkRat (787021) 1000000), (mkRat (977601) 1000000)), ((mkRat (312331) 1000000), (mkRat (227203) 250000)), ((mkRat (101481) 1000000), (mkRat (401017) 1000000)), ((mkRat (95127) 1000000), (mkRat (267057) 1000000)), ((mkRat (60349) 500000), (mkRat (271843) 500000)), ((mkRat (145589) 500000), (mkRat (921) 1250)), ((mkRat (302149) 1000000), (mkRat (439391) 500000)), ((mkRat (123617) 1000000), (mkRat (519223) 1000000)), ((mkRat (878607) 1000000), 1), ((mkRat (19871) 40000), (mkRat (88163) 100000)), ((mkRat (759401) 1000000), (mkRat (440397) 500000)), ((mkRat (707553) 1000000), 1), ((mkRat (48683) 125000), (mkRat (388071) 500000)), ((mkRat (106251) 250000), (mkRat (405253) 500000))]

def bittt_node_rmpppmmmmppppmStage1Facts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmpppmmmmppppmStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmppppmStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmppppmStage1Facts1 : List SFact := bittt_node_rmpppmmmmppppmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppmStage1Facts0
theorem bittt_node_rmpppmmmmppppmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts0 bittt_node_rmpppmmmmppppmStage1SignData1 = some bittt_node_rmpppmmmmppppmStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmppppmStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmppppmStage1Facts2 : List SFact := bittt_node_rmpppmmmmppppmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppmStage1Facts1
theorem bittt_node_rmpppmmmmppppmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts1 bittt_node_rmpppmmmmppppmStage1SignData2 = some bittt_node_rmpppmmmmppppmStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmppppmStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmppppmStage1Facts3 : List SFact := bittt_node_rmpppmmmmppppmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppmStage1Facts2
theorem bittt_node_rmpppmmmmppppmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts2 bittt_node_rmpppmmmmppppmStage1SignData3 = some bittt_node_rmpppmmmmppppmStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmppppmStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmppppmStage1Facts4 : List SFact := bittt_node_rmpppmmmmppppmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppmStage1Facts3
theorem bittt_node_rmpppmmmmppppmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts3 bittt_node_rmpppmmmmppppmStage1SignData4 = some bittt_node_rmpppmmmmppppmStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmppppmStage1.signs.drop 32).take 7
def bittt_node_rmpppmmmmppppmStage1Facts5 : List SFact := bittt_node_rmpppmmmmppppmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppmStage1Facts4
theorem bittt_node_rmpppmmmmppppmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts4 bittt_node_rmpppmmmmppppmStage1SignData5 = some bittt_node_rmpppmmmmppppmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts0 bittt_node_rmpppmmmmppppmStage1.signs = some bittt_node_rmpppmmmmppppmStage1Facts5 := by
  let chunks := bittt_node_rmpppmmmmppppmStage1SignData1 ++ (bittt_node_rmpppmmmmppppmStage1SignData2 ++ (bittt_node_rmpppmmmmppppmStage1SignData3 ++ (bittt_node_rmpppmmmmppppmStage1SignData4 ++ (bittt_node_rmpppmmmmppppmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmppppmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts0 steps = some bittt_node_rmpppmmmmppppmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmppppmStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmppppmStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmppppmStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmppppmStage1Signs4_checked (bittt_node_rmpppmmmmppppmStage1Signs5_checked)))))

theorem bittt_node_rmpppmmmmppppmStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage1.area.seeds (48,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Seeds_checked : bittt_node_rmpppmmmmppppmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppppmStage1Seeds0_checked, bittt_node_rmpppmmmmppppmStage1Seeds1_checked, bittt_node_rmpppmmmmppppmStage1Seeds2_checked, bittt_node_rmpppmmmmppppmStage1Seeds3_checked, bittt_node_rmpppmmmmppppmStage1Seeds4_checked, bittt_node_rmpppmmmmppppmStage1Seeds5_checked, bittt_node_rmpppmmmmppppmStage1Seeds6_checked]

def bittt_node_rmpppmmmmppppmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (787021) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (38314543343) 125000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (312331) 1000000))⟩,
    ⟨34, true, ((mkRat (892905603031) 1000000000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (177169816251) 500000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (222113880003) 250000000000))⟩,
    ⟨13, false, ((mkRat (977601) 1000000))⟩,
    ⟨14, false, ((mkRat (261075190257) 1000000000000))⟩,
    ⟨17, false, ((mkRat (977601) 1000000))⟩,
    ⟨18, false, ((mkRat (430532547597) 500000000000))⟩,
    ⟨24, false, ((mkRat (227203) 250000))⟩,
    ⟨34, false, ((mkRat (990346416913) 1000000000000))⟩,
    ⟨35, false, ((mkRat (362275723131) 500000000000))⟩,
    ⟨37, false, ((mkRat (792468083033) 1000000000000))⟩,
    ⟨47, false, ((mkRat (38109731383) 40000000000))⟩,
    ⟨48, false, ((mkRat (813486605769) 1000000000000))⟩,
    ⟨124, false, ((mkRat (80747467629) 200000000000))⟩,
    ⟨348, false, ((mkRat (705936727173) 1000000000000))⟩,
    ⟨345, false, ((mkRat (618347) 1000000))⟩,
    ⟨49, false, ((mkRat (627487) 1000000))⟩,
    ⟨15, true, ((mkRat (50053) 500000))⟩,
    ⟨25, true, ((mkRat (96723) 1000000))⟩,
    ⟨135, true, ((mkRat (56909) 500000))⟩,
    ⟨136, true, ((mkRat (115627) 1000000))⟩,
    ⟨134, true, ((mkRat (146121) 1000000))⟩,
    ⟨348, true, ((mkRat (290389) 1000000))⟩,
    ⟨78, true, ((mkRat (34527) 250000))⟩,
    ⟨135, true, ((mkRat (148473) 1000000))⟩,
    ⟨189, true, ((mkRat (13893) 125000))⟩,
    ⟨245, true, ((mkRat (125941) 1000000))⟩,
    ⟨79, true, ((mkRat (8629) 50000))⟩,
    ⟨379, true, ((mkRat (99251) 1000000))⟩,
    ⟨489, true, ((mkRat (111597) 1000000))⟩,
    ⟨479, true, ((mkRat (2591) 25000))⟩,
    ⟨389, true, ((mkRat (2298) 15625))⟩,
    ⟨38, true, ((mkRat (369807) 1000000))⟩,
    ⟨123, true, ((mkRat (301627) 1000000))⟩,
    ⟨347, true, ((mkRat (295891) 1000000))⟩,
    ⟨234, true, ((mkRat (91293) 500000))⟩,
    ⟨345, true, ((mkRat (571) 2500))⟩,
    ⟨459, true, ((mkRat (3789) 31250))⟩,
    ⟨489, true, ((mkRat (150173) 1000000))⟩,
    ⟨35, false, ((mkRat (668947) 1000000))⟩,
    ⟨136, true, ((mkRat (16257) 125000))⟩,
    ⟨346, true, ((mkRat (9743) 62500))⟩,
    ⟨19, false, ((mkRat (633517) 1000000))⟩,
    ⟨49, false, ((mkRat (285157) 500000))⟩,
    ⟨379, true, ((mkRat (150531) 1000000))⟩,
    ⟨16, false, ((mkRat (150909) 200000))⟩,
    ⟨49, true, ((mkRat (19203) 62500))⟩,
    ⟨123, true, ((mkRat (39507) 125000))⟩,
    ⟨347, true, ((mkRat (347171) 1000000))⟩,
    ⟨348, true, ((mkRat (78049) 200000))⟩,
    ⟨134, true, ((mkRat (160769) 1000000))⟩,
    ⟨25, true, ((mkRat (49393) 500000))⟩,
    ⟨78, true, ((mkRat (28029) 200000))⟩,
    ⟨135, true, ((mkRat (30453) 200000))⟩,
    ⟨245, true, ((mkRat (127729) 1000000))⟩,
    ⟨79, true, ((mkRat (18183) 100000))⟩,
    ⟨456, true, ((mkRat (27271) 250000))⟩,
    ⟨479, true, ((mkRat (104639) 1000000))⟩,
    ⟨389, true, ((mkRat (165023) 1000000))⟩,
    ⟨37, true, ((mkRat (287333) 1000000))⟩,
    ⟨38, true, ((mkRat (469663) 1000000))⟩,
    ⟨39, true, ((mkRat (415591) 1000000))⟩,
    ⟨46, true, ((mkRat (73771) 250000))⟩,
    ⟨347, true, ((mkRat (34817) 100000))⟩,
    ⟨348, true, ((mkRat (102049) 250000))⟩,
    ⟨459, true, ((mkRat (126369) 1000000))⟩,
    ⟨345, true, ((mkRat (247329) 1000000))⟩,
    ⟨35, false, ((mkRat (325009) 500000))⟩,
    ⟨136, true, ((mkRat (67193) 500000))⟩,
    ⟨346, true, ((mkRat (2549) 15625))⟩,
    ⟨379, true, ((mkRat (79023) 500000))⟩,
    ⟨16, false, ((mkRat (150043) 200000))⟩,
    ⟨49, true, ((mkRat (312369) 1000000))⟩,
    ⟨123, true, ((mkRat (160193) 500000))⟩,
    ⟨347, true, ((mkRat (71137) 200000))⟩,
    ⟨25, true, ((mkRat (99593) 1000000))⟩,
    ⟨78, true, ((mkRat (1533) 10000))⟩,
    ⟨135, true, ((mkRat (38177) 250000))⟩,
    ⟨245, true, ((mkRat (63931) 500000))⟩,
    ⟨79, true, ((mkRat (46171) 250000))⟩,
    ⟨479, true, ((mkRat (104947) 1000000))⟩,
    ⟨389, true, ((mkRat (2612) 15625))⟩,
    ⟨37, true, ((mkRat (295847) 1000000))⟩,
    ⟨38, true, ((mkRat (243807) 500000))⟩,
    ⟨347, true, ((mkRat (355993) 1000000))⟩,
    ⟨348, true, ((mkRat (410341) 1000000))⟩,
    ⟨459, true, ((mkRat (63633) 500000))⟩,
    ⟨345, true, ((mkRat (251843) 1000000))⟩,
    ⟨35, false, ((mkRat (10086) 15625))⟩,
    ⟨136, true, ((mkRat (13539) 100000))⟩,
    ⟨346, true, ((mkRat (164927) 1000000))⟩,
    ⟨379, true, ((mkRat (2508) 15625))⟩,
    ⟨16, false, ((mkRat (749211) 1000000))⟩,
    ⟨49, true, ((mkRat (156633) 500000))⟩,
    ⟨123, true, ((mkRat (32139) 100000))⟩,
    ⟨347, true, ((mkRat (358459) 1000000))⟩,
    ⟨25, true, ((mkRat (99653) 1000000))⟩,
    ⟨78, true, ((mkRat (31133) 200000))⟩,
    ⟨135, true, ((mkRat (152811) 1000000))⟩,
    ⟨245, true, ((mkRat (1998) 15625))⟩,
    ⟨79, true, ((mkRat (185361) 1000000))⟩,
    ⟨479, true, ((mkRat (5251) 50000))⟩,
    ⟨389, true, ((mkRat (168781) 1000000))⟩,
    ⟨37, true, ((mkRat (298621) 1000000))⟩,
    ⟨38, true, ((mkRat (489759) 1000000))⟩,
    ⟨347, true, ((mkRat (89633) 250000))⟩,
    ⟨348, true, ((mkRat (205977) 500000))⟩,
    ⟨459, true, ((mkRat (12743) 100000))⟩,
    ⟨345, true, ((mkRat (50441) 200000))⟩,
    ⟨35, false, ((mkRat (322571) 500000))⟩,
    ⟨16, false, ((mkRat (747511) 1000000))⟩,
    ⟨136, true, ((mkRat (3387) 25000))⟩,
    ⟨346, true, ((mkRat (10317) 62500))⟩,
    ⟨379, true, ((mkRat (80657) 500000))⟩,
    ⟨49, true, ((mkRat (31343) 100000))⟩,
    ⟨123, true, ((mkRat (8037) 25000))⟩,
    ⟨347, true, ((mkRat (179667) 500000))⟩,
    ⟨25, true, ((mkRat (49829) 500000))⟩,
    ⟨78, true, ((mkRat (38987) 250000))⟩,
    ⟨135, true, ((mkRat (7641) 50000))⟩,
    ⟨245, true, ((mkRat (127873) 1000000))⟩,
    ⟨79, true, ((mkRat (92757) 500000))⟩,
    ⟨479, true, ((mkRat (105037) 1000000))⟩,
    ⟨389, true, ((mkRat (169303) 1000000))⟩,
    ⟨24, true, ((mkRat (320531) 1000000))⟩,
    ⟨37, true, ((mkRat (37437) 125000))⟩,
    ⟨38, true, ((mkRat (122843) 250000))⟩,
    ⟨347, true, ((mkRat (359351) 1000000))⟩,
    ⟨348, true, ((mkRat (103119) 250000))⟩,
    ⟨459, true, ((mkRat (127457) 1000000))⟩,
    ⟨345, true, ((mkRat (15777) 62500))⟩,
    ⟨35, false, ((mkRat (128983) 200000))⟩,
    ⟨16, false, ((mkRat (747367) 1000000))⟩,
    ⟨136, true, ((mkRat (135529) 1000000))⟩,
    ⟨346, true, ((mkRat (165163) 1000000))⟩,
    ⟨379, true, ((mkRat (161569) 1000000))⟩,
    ⟨49, true, ((mkRat (313457) 1000000))⟩,
    ⟨123, true, ((mkRat (321529) 1000000))⟩,
    ⟨347, true, ((mkRat (179803) 500000))⟩,
    ⟨78, true, ((mkRat (488) 3125))⟩,
    ⟨135, true, ((mkRat (6113) 40000))⟩,
    ⟨79, true, ((mkRat (92789) 500000))⟩,
    ⟨479, true, ((mkRat (26261) 250000))⟩,
    ⟨37, true, ((mkRat (37471) 125000))⟩,
    ⟨38, true, ((mkRat (245947) 500000))⟩,
    ⟨347, true, ((mkRat (359613) 1000000))⟩,
    ⟨459, true, ((mkRat (127463) 1000000))⟩,
    ⟨345, true, ((mkRat (126231) 500000))⟩,
    ⟨35, false, ((mkRat (128977) 200000))⟩,
    ⟨16, false, ((mkRat (373639) 500000))⟩,
    ⟨346, true, ((mkRat (6607) 40000))⟩,
    ⟨379, true, ((mkRat (3233) 20000))⟩,
    ⟨49, true, ((mkRat (313463) 1000000))⟩,
    ⟨347, true, ((mkRat (179847) 500000))⟩,
    ⟨78, true, ((mkRat (156229) 1000000))⟩,
    ⟨79, true, ((mkRat (92799) 500000))⟩,
    ⟨479, true, ((mkRat (52523) 500000))⟩,
    ⟨389, true, ((mkRat (169519) 1000000))⟩,
    ⟨37, true, ((mkRat (18741) 62500))⟩,
    ⟨347, true, ((mkRat (22481) 62500))⟩,
    ⟨348, true, ((mkRat (103173) 250000))⟩,
    ⟨459, true, ((mkRat (15933) 125000))⟩,
    ⟨345, true, ((mkRat (126237) 500000))⟩,
    ⟨35, false, ((mkRat (644873) 1000000))⟩,
    ⟨16, false, ((mkRat (373633) 500000))⟩,
    ⟨136, true, ((mkRat (135539) 1000000))⟩,
    ⟨346, true, ((mkRat (8259) 50000))⟩,
    ⟨469, true, ((mkRat (32441) 250000))⟩,
    ⟨379, true, ((mkRat (6467) 40000))⟩,
    ⟨49, true, ((mkRat (39183) 125000))⟩,
    ⟨123, true, ((mkRat (321539) 1000000))⟩,
    ⟨347, true, ((mkRat (359721) 1000000))⟩,
    ⟨135, true, ((mkRat (76413) 500000))⟩,
    ⟨389, true, ((mkRat (2649) 15625))⟩,
    ⟨37, true, ((mkRat (299883) 1000000))⟩,
    ⟨38, true, ((mkRat (49211) 100000))⟩,
    ⟨348, true, ((mkRat (412709) 1000000))⟩,
    ⟨345, true, ((mkRat (252477) 1000000))⟩,
    ⟨35, false, ((mkRat (64487) 100000))⟩,
    ⟨346, true, ((mkRat (165181) 1000000))⟩,
    ⟨379, true, ((mkRat (161683) 1000000))⟩,
    ⟨46, false, ((mkRat (366083) 500000))⟩,
    ⟨347, true, ((mkRat (359729) 1000000))⟩,
    ⟨78, true, ((mkRat (156257) 1000000))⟩,
    ⟨158, true, ((mkRat (12189) 62500))⟩,
    ⟨79, true, ((mkRat (185607) 1000000))⟩,
    ⟨479, true, ((mkRat (105047) 1000000))⟩,
    ⟨389, true, ((mkRat (169541) 1000000))⟩,
    ⟨37, true, ((mkRat (299891) 1000000))⟩,
    ⟨38, true, ((mkRat (492127) 1000000))⟩,
    ⟨347, true, ((mkRat (35973) 100000))⟩,
    ⟨348, true, ((mkRat (206357) 500000))⟩,
    ⟨458, true, ((mkRat (219691) 1000000))⟩,
    ⟨689, true, ((mkRat (50991) 500000))⟩,
    ⟨379, true, ((mkRat (80843) 500000))⟩,
    ⟨159, true, ((mkRat (119167) 1000000))⟩,
    ⟨15, false, ((mkRat (8427) 20000))⟩,
    ⟨347, true, ((mkRat (359733) 1000000))⟩,
    ⟨468, true, ((mkRat (381919) 1000000))⟩,
    ⟨139, true, ((mkRat (7699) 50000))⟩,
    ⟨389, true, ((mkRat (84771) 500000))⟩,
    ⟨137, true, ((mkRat (204333) 500000))⟩]
theorem bittt_node_rmpppmmmmppppmStage1Records_eq : bittt_node_rmpppmmmmppppmStage1Records = bittt_node_rmpppmmmmppppmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmppppmStage1Area0_checked :
    bittt_node_rmpppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Area1_checked :
    bittt_node_rmpppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Area2_checked :
    bittt_node_rmpppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Area3_checked :
    bittt_node_rmpppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Area4_checked :
    bittt_node_rmpppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Area5_checked :
    bittt_node_rmpppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Area6_checked :
    bittt_node_rmpppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Area7_checked :
    bittt_node_rmpppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Area8_checked :
    bittt_node_rmpppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Area9_checked :
    bittt_node_rmpppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Area10_checked :
    bittt_node_rmpppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Area11_checked :
    bittt_node_rmpppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Area12_checked :
    bittt_node_rmpppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Area13_checked :
    bittt_node_rmpppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Area14_checked :
    bittt_node_rmpppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Area15_checked :
    bittt_node_rmpppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records (180,7) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Area_checked :
    bittt_node_rmpppmmmmppppmStage1.area.check .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmppppmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 7)] bittt_node_rmpppmmmmppppmStage1Records_eq (by decide +kernel) bittt_node_rmpppmmmmppppmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppppmStage1Area0_checked, bittt_node_rmpppmmmmppppmStage1Area1_checked, bittt_node_rmpppmmmmppppmStage1Area2_checked, bittt_node_rmpppmmmmppppmStage1Area3_checked, bittt_node_rmpppmmmmppppmStage1Area4_checked, bittt_node_rmpppmmmmppppmStage1Area5_checked, bittt_node_rmpppmmmmppppmStage1Area6_checked, bittt_node_rmpppmmmmppppmStage1Area7_checked, bittt_node_rmpppmmmmppppmStage1Area8_checked, bittt_node_rmpppmmmmppppmStage1Area9_checked, bittt_node_rmpppmmmmppppmStage1Area10_checked, bittt_node_rmpppmmmmppppmStage1Area11_checked, bittt_node_rmpppmmmmppppmStage1Area12_checked, bittt_node_rmpppmmmmppppmStage1Area13_checked, bittt_node_rmpppmmmmppppmStage1Area14_checked, bittt_node_rmpppmmmmppppmStage1Area15_checked]

theorem bittt_node_rmpppmmmmppppmStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Factors2_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Factors3_checked :
    (listSlice bittt_node_rmpppmmmmppppmStage1.coordinate.factors (24,2)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Factors_checked : bittt_node_rmpppmmmmppppmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppppmStage1Factors0_checked, bittt_node_rmpppmmmmppppmStage1Factors1_checked, bittt_node_rmpppmmmmppppmStage1Factors2_checked, bittt_node_rmpppmmmmppppmStage1Factors3_checked]

def bittt_node_rmpppmmmmppppmStage1CutData1 : List Cut := (bittt_node_rmpppmmmmppppmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmppppmStage1CutBox1 : Box := [((mkRat (31517) 40000), (mkRat (977601) 1000000)), ((mkRat (320531) 1000000), (mkRat (227203) 250000)), ((mkRat (102331) 1000000), (mkRat (401017) 1000000)), ((mkRat (95127) 1000000), (mkRat (264001) 1000000)), ((mkRat (60349) 500000), (mkRat (271843) 500000)), ((mkRat (145589) 500000), (mkRat (921) 1250)), ((mkRat (302149) 1000000), (mkRat (439391) 500000)), ((mkRat (123617) 1000000), (mkRat (519223) 1000000)), ((mkRat (878607) 1000000), 1), ((mkRat (19871) 40000), (mkRat (88163) 100000)), ((mkRat (761307) 1000000), (mkRat (440397) 500000)), ((mkRat (707553) 1000000), 1), ((mkRat (48683) 125000), (mkRat (388071) 500000)), ((mkRat (106251) 250000), (mkRat (405253) 500000))]
theorem bittt_node_rmpppmmmmppppmStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1CutData1 = some bittt_node_rmpppmmmmppppmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage1CutData2 : List Cut := (bittt_node_rmpppmmmmppppmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmppppmStage1CutBox2 : Box := [((mkRat (31517) 40000), (mkRat (977601) 1000000)), ((mkRat (320531) 1000000), (mkRat (453893) 500000)), ((mkRat (102331) 1000000), (mkRat (401017) 1000000)), ((mkRat (95127) 1000000), (mkRat (264001) 1000000)), ((mkRat (60349) 500000), (mkRat (271843) 500000)), ((mkRat (145589) 500000), (mkRat (921) 1250)), ((mkRat (302149) 1000000), (mkRat (439391) 500000)), ((mkRat (123617) 1000000), (mkRat (519223) 1000000)), ((mkRat (878607) 1000000), 1), ((mkRat (510997) 1000000), (mkRat (88161) 100000)), ((mkRat (761307) 1000000), (mkRat (440331) 500000)), ((mkRat (707553) 1000000), 1), ((mkRat (48683) 125000), (mkRat (388071) 500000)), ((mkRat (106251) 250000), (mkRat (405253) 500000))]
theorem bittt_node_rmpppmmmmppppmStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage1CutBox1 bittt_node_rmpppmmmmppppmStage1CutData2 = some bittt_node_rmpppmmmmppppmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage1CutData3 : List Cut := (bittt_node_rmpppmmmmppppmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmppppmStage1CutBox3 : Box := [((mkRat (31517) 40000), (mkRat (974389) 1000000)), ((mkRat (320531) 1000000), (mkRat (453893) 500000)), ((mkRat (102331) 1000000), (mkRat (401017) 1000000)), ((mkRat (95127) 1000000), (mkRat (264001) 1000000)), ((mkRat (60349) 500000), (mkRat (13369) 25000)), ((mkRat (145589) 500000), (mkRat (72033) 100000)), ((mkRat (302149) 1000000), (mkRat (439391) 500000)), ((mkRat (123617) 1000000), (mkRat (513811) 1000000)), ((mkRat (878607) 1000000), 1), ((mkRat (510997) 1000000), (mkRat (88161) 100000)), ((mkRat (761307) 1000000), (mkRat (440331) 500000)), ((mkRat (707553) 1000000), 1), ((mkRat (48683) 125000), (mkRat (388071) 500000)), ((mkRat (106251) 250000), (mkRat (202207) 250000))]
theorem bittt_node_rmpppmmmmppppmStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage1CutBox2 bittt_node_rmpppmmmmppppmStage1CutData3 = some bittt_node_rmpppmmmmppppmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage1CutData4 : List Cut := (bittt_node_rmpppmmmmppppmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmppppmStage1CutBox4 : Box := [((mkRat (31517) 40000), (mkRat (974389) 1000000)), ((mkRat (320531) 1000000), (mkRat (453893) 500000)), ((mkRat (102331) 1000000), (mkRat (401017) 1000000)), ((mkRat (95127) 1000000), (mkRat (264001) 1000000)), ((mkRat (60349) 500000), (mkRat (13369) 25000)), ((mkRat (291351) 1000000), (mkRat (72033) 100000)), ((mkRat (302149) 1000000), (mkRat (439391) 500000)), ((mkRat (123919) 1000000), (mkRat (513811) 1000000)), ((mkRat (878607) 1000000), 1), ((mkRat (510997) 1000000), (mkRat (88161) 100000)), ((mkRat (761307) 1000000), (mkRat (440331) 500000)), ((mkRat (707553) 1000000), 1), ((mkRat (195717) 500000), (mkRat (153589) 200000)), ((mkRat (427183) 1000000), (mkRat (202207) 250000))]
theorem bittt_node_rmpppmmmmppppmStage1Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage1CutBox3 bittt_node_rmpppmmmmppppmStage1CutData4 = some bittt_node_rmpppmmmmppppmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage1CutData5 : List Cut := (bittt_node_rmpppmmmmppppmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmppppmStage1CutBox5 : Box := [((mkRat (31517) 40000), (mkRat (974389) 1000000)), ((mkRat (320531) 1000000), (mkRat (453893) 500000)), ((mkRat (102331) 1000000), (mkRat (401017) 1000000)), ((mkRat (95127) 1000000), (mkRat (264001) 1000000)), ((mkRat (24143) 200000), (mkRat (13369) 25000)), ((mkRat (291351) 1000000), (mkRat (72033) 100000)), ((mkRat (38359) 125000), (mkRat (867813) 1000000)), ((mkRat (123919) 1000000), (mkRat (513811) 1000000)), ((mkRat (110081) 125000), 1), ((mkRat (510997) 1000000), (mkRat (88161) 100000)), ((mkRat (761307) 1000000), (mkRat (440331) 500000)), ((mkRat (707553) 1000000), 1), ((mkRat (195717) 500000), (mkRat (153589) 200000)), ((mkRat (227823) 500000), (mkRat (202207) 250000))]
theorem bittt_node_rmpppmmmmppppmStage1Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage1CutBox4 bittt_node_rmpppmmmmppppmStage1CutData5 = some bittt_node_rmpppmmmmppppmStage1CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage1CutData6 : List Cut := (bittt_node_rmpppmmmmppppmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmppppmStage1CutBox6 : Box := [((mkRat (788043) 1000000), (mkRat (974389) 1000000)), ((mkRat (320531) 1000000), (mkRat (453893) 500000)), ((mkRat (102447) 1000000), (mkRat (401017) 1000000)), ((mkRat (95127) 1000000), (mkRat (32953) 125000)), ((mkRat (24143) 200000), (mkRat (13369) 25000)), ((mkRat (291351) 1000000), (mkRat (72033) 100000)), ((mkRat (38359) 125000), (mkRat (867813) 1000000)), ((mkRat (123919) 1000000), (mkRat (513811) 1000000)), ((mkRat (110081) 125000), 1), ((mkRat (510997) 1000000), (mkRat (88161) 100000)), ((mkRat (152271) 200000), (mkRat (440331) 500000)), ((mkRat (708063) 1000000), 1), ((mkRat (195717) 500000), (mkRat (153589) 200000)), ((mkRat (227823) 500000), (mkRat (202207) 250000))]
theorem bittt_node_rmpppmmmmppppmStage1Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage1CutBox5 bittt_node_rmpppmmmmppppmStage1CutData6 = some bittt_node_rmpppmmmmppppmStage1CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage1CutData7 : List Cut := (bittt_node_rmpppmmmmppppmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmppppmStage1CutBox7 : Box := [((mkRat (788043) 1000000), (mkRat (974389) 1000000)), ((mkRat (320531) 1000000), (mkRat (906079) 1000000)), ((mkRat (102447) 1000000), (mkRat (401017) 1000000)), ((mkRat (23861) 250000), (mkRat (32953) 125000)), ((mkRat (24143) 200000), (mkRat (13369) 25000)), ((mkRat (291351) 1000000), (mkRat (72033) 100000)), ((mkRat (38359) 125000), (mkRat (867813) 1000000)), ((mkRat (123919) 1000000), (mkRat (513811) 1000000)), ((mkRat (110081) 125000), 1), ((mkRat (511113) 1000000), (mkRat (881559) 1000000)), ((mkRat (152271) 200000), (mkRat (440321) 500000)), ((mkRat (708063) 1000000), 1), ((mkRat (195717) 500000), (mkRat (153589) 200000)), ((mkRat (227823) 500000), (mkRat (202207) 250000))]
theorem bittt_node_rmpppmmmmppppmStage1Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage1CutBox6 bittt_node_rmpppmmmmppppmStage1CutData7 = some bittt_node_rmpppmmmmppppmStage1CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage1CutData8 : List Cut := (bittt_node_rmpppmmmmppppmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmppppmStage1CutBox8 : Box := [((mkRat (788043) 1000000), (mkRat (974007) 1000000)), ((mkRat (320531) 1000000), (mkRat (906079) 1000000)), ((mkRat (102447) 1000000), (mkRat (401017) 1000000)), ((mkRat (23861) 250000), (mkRat (32953) 125000)), ((mkRat (24143) 200000), (mkRat (534679) 1000000)), ((mkRat (291351) 1000000), (mkRat (72021) 100000)), ((mkRat (38359) 125000), (mkRat (867813) 1000000)), ((mkRat (123919) 1000000), (mkRat (256801) 500000)), ((mkRat (110081) 125000), 1), ((mkRat (511113) 1000000), (mkRat (881559) 1000000)), ((mkRat (152271) 200000), (mkRat (440321) 500000)), ((mkRat (708063) 1000000), 1), ((mkRat (195717) 500000), (mkRat (153589) 200000)), ((mkRat (227823) 500000), (mkRat (404373) 500000))]
theorem bittt_node_rmpppmmmmppppmStage1Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage1CutBox7 bittt_node_rmpppmmmmppppmStage1CutData8 = some bittt_node_rmpppmmmmppppmStage1CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage1CutData9 : List Cut := (bittt_node_rmpppmmmmppppmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmppppmStage1CutBox9 : Box := [((mkRat (788043) 1000000), (mkRat (974007) 1000000)), ((mkRat (320531) 1000000), (mkRat (906079) 1000000)), ((mkRat (102447) 1000000), (mkRat (401017) 1000000)), ((mkRat (23861) 250000), (mkRat (32953) 125000)), ((mkRat (120809) 1000000), (mkRat (534679) 1000000)), ((mkRat (145683) 500000), (mkRat (72021) 100000)), ((mkRat (38359) 125000), (mkRat (867813) 1000000)), ((mkRat (62219) 500000), (mkRat (256801) 500000)), ((mkRat (110081) 125000), 1), ((mkRat (511113) 1000000), (mkRat (881559) 1000000)), ((mkRat (152271) 200000), (mkRat (440321) 500000)), ((mkRat (708063) 1000000), 1), ((mkRat (78361) 200000), (mkRat (382069) 500000)), ((mkRat (227823) 500000), (mkRat (404373) 500000))]
theorem bittt_node_rmpppmmmmppppmStage1Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage1CutBox8 bittt_node_rmpppmmmmppppmStage1CutData9 = some bittt_node_rmpppmmmmppppmStage1CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage1CutData10 : List Cut := (bittt_node_rmpppmmmmppppmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmppppmStage1CutBox10 : Box := [((mkRat (788043) 1000000), (mkRat (974007) 1000000)), ((mkRat (320531) 1000000), (mkRat (906079) 1000000)), ((mkRat (102447) 1000000), (mkRat (400807) 1000000)), ((mkRat (23861) 250000), (mkRat (32953) 125000)), ((mkRat (120809) 1000000), (mkRat (534679) 1000000)), ((mkRat (145683) 500000), (mkRat (72021) 100000)), ((mkRat (3837) 12500), (mkRat (216891) 250000)), ((mkRat (62219) 500000), (mkRat (256801) 500000)), ((mkRat (880721) 1000000), 1), ((mkRat (511113) 1000000), (mkRat (881559) 1000000)), ((mkRat (152271) 200000), (mkRat (440321) 500000)), ((mkRat (708063) 1000000), 1), ((mkRat (78361) 200000), (mkRat (382069) 500000)), ((mkRat (45573) 100000), (mkRat (404373) 500000))]
theorem bittt_node_rmpppmmmmppppmStage1Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage1CutBox9 bittt_node_rmpppmmmmppppmStage1CutData10 = some bittt_node_rmpppmmmmppppmStage1CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage1CutData11 : List Cut := (bittt_node_rmpppmmmmppppmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmppppmStage1CutBox11 : Box := [((mkRat (788061) 1000000), (mkRat (974007) 1000000)), ((mkRat (320531) 1000000), (mkRat (906079) 1000000)), ((mkRat (1283) 12500), (mkRat (400807) 1000000)), ((mkRat (23861) 250000), (mkRat (131769) 500000)), ((mkRat (120809) 1000000), (mkRat (534679) 1000000)), ((mkRat (145683) 500000), (mkRat (72021) 100000)), ((mkRat (3837) 12500), (mkRat (216891) 250000)), ((mkRat (62219) 500000), (mkRat (256801) 500000)), ((mkRat (880721) 1000000), 1), ((mkRat (511113) 1000000), (mkRat (881559) 1000000)), ((mkRat (152319) 200000), (mkRat (440321) 500000)), ((mkRat (708219) 1000000), 1), ((mkRat (78361) 200000), (mkRat (382069) 500000)), ((mkRat (45573) 100000), (mkRat (404373) 500000))]
theorem bittt_node_rmpppmmmmppppmStage1Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage1CutBox10 bittt_node_rmpppmmmmppppmStage1CutData11 = some bittt_node_rmpppmmmmppppmStage1CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage1CutData12 : List Cut := (bittt_node_rmpppmmmmppppmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmppppmStage1CutBox12 : Box := [((mkRat (788061) 1000000), (mkRat (974007) 1000000)), ((mkRat (320531) 1000000), (mkRat (905997) 1000000)), ((mkRat (1283) 12500), (mkRat (400807) 1000000)), ((mkRat (95481) 1000000), (mkRat (131769) 500000)), ((mkRat (120809) 1000000), (mkRat (534679) 1000000)), ((mkRat (145683) 500000), (mkRat (72021) 100000)), ((mkRat (3837) 12500), (mkRat (216891) 250000)), ((mkRat (62219) 500000), (mkRat (256801) 500000)), ((mkRat (880721) 1000000), 1), ((mkRat (255653) 500000), (mkRat (220387) 250000)), ((mkRat (152319) 200000), (mkRat (220151) 250000)), ((mkRat (708219) 1000000), 1), ((mkRat (78361) 200000), (mkRat (382069) 500000)), ((mkRat (45573) 100000), (mkRat (404373) 500000))]
theorem bittt_node_rmpppmmmmppppmStage1Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage1CutBox11 bittt_node_rmpppmmmmppppmStage1CutData12 = some bittt_node_rmpppmmmmppppmStage1CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage1CutData13 : List Cut := (bittt_node_rmpppmmmmppppmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmppppmStage1CutBox13 : Box := [((mkRat (788061) 1000000), (mkRat (486951) 500000)), ((mkRat (320531) 1000000), (mkRat (905997) 1000000)), ((mkRat (1283) 12500), (mkRat (400807) 1000000)), ((mkRat (95481) 1000000), (mkRat (131769) 500000)), ((mkRat (120809) 1000000), (mkRat (534667) 1000000)), ((mkRat (145683) 500000), (mkRat (720183) 1000000)), ((mkRat (3837) 12500), (mkRat (216891) 250000)), ((mkRat (62219) 500000), (mkRat (128389) 250000)), ((mkRat (880721) 1000000), 1), ((mkRat (255653) 500000), (mkRat (220387) 250000)), ((mkRat (152319) 200000), (mkRat (220151) 250000)), ((mkRat (708219) 1000000), 1), ((mkRat (78361) 200000), (mkRat (382069) 500000)), ((mkRat (45573) 100000), (mkRat (808727) 1000000))]
theorem bittt_node_rmpppmmmmppppmStage1Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage1CutBox12 bittt_node_rmpppmmmmppppmStage1CutData13 = some bittt_node_rmpppmmmmppppmStage1CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage1CutData14 : List Cut := (bittt_node_rmpppmmmmppppmStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmmppppmStage1CutBox14 : Box := [((mkRat (788061) 1000000), (mkRat (486951) 500000)), ((mkRat (320531) 1000000), (mkRat (905997) 1000000)), ((mkRat (1283) 12500), (mkRat (400807) 1000000)), ((mkRat (95481) 1000000), (mkRat (131769) 500000)), ((mkRat (120823) 1000000), (mkRat (534667) 1000000)), ((mkRat (291399) 1000000), (mkRat (720183) 1000000)), ((mkRat (3837) 12500), (mkRat (216891) 250000)), ((mkRat (62253) 500000), (mkRat (128389) 250000)), ((mkRat (880721) 1000000), 1), ((mkRat (255653) 500000), (mkRat (220387) 250000)), ((mkRat (152319) 200000), (mkRat (220151) 250000)), ((mkRat (708219) 1000000), 1), ((mkRat (391917) 1000000), (mkRat (764087) 1000000)), ((mkRat (45573) 100000), (mkRat (808727) 1000000))]
theorem bittt_node_rmpppmmmmppppmStage1Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage1CutBox13 bittt_node_rmpppmmmmppppmStage1CutData14 = some bittt_node_rmpppmmmmppppmStage1CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage1CutData15 : List Cut := (bittt_node_rmpppmmmmppppmStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmpppmmmmppppmStage1CutBox15 : Box := [((mkRat (788061) 1000000), (mkRat (486951) 500000)), ((mkRat (320531) 1000000), (mkRat (905997) 1000000)), ((mkRat (1283) 12500), (mkRat (400783) 1000000)), ((mkRat (95481) 1000000), (mkRat (131769) 500000)), ((mkRat (120823) 1000000), (mkRat (534667) 1000000)), ((mkRat (291399) 1000000), (mkRat (720183) 1000000)), ((mkRat (306971) 1000000), (mkRat (216877) 250000)), ((mkRat (62253) 500000), (mkRat (128389) 250000)), ((mkRat (27531) 31250), 1), ((mkRat (255653) 500000), (mkRat (220387) 250000)), ((mkRat (152319) 200000), (mkRat (220151) 250000)), ((mkRat (708219) 1000000), 1), ((mkRat (391917) 1000000), (mkRat (764087) 1000000)), ((mkRat (455817) 1000000), (mkRat (808727) 1000000))]
theorem bittt_node_rmpppmmmmppppmStage1Cut15_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage1CutBox14 bittt_node_rmpppmmmmppppmStage1CutData15 = some bittt_node_rmpppmmmmppppmStage1CutBox15 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmStage1CutData16 : List Cut := (bittt_node_rmpppmmmmppppmStage1.coordinate.updates.drop 75).take 1
def bittt_node_rmpppmmmmppppmStage1CutBox16 : Box := [((mkRat (788061) 1000000), (mkRat (486951) 500000)), ((mkRat (320531) 1000000), (mkRat (905997) 1000000)), ((mkRat (1283) 12500), (mkRat (400783) 1000000)), ((mkRat (95481) 1000000), (mkRat (131769) 500000)), ((mkRat (120823) 1000000), (mkRat (534667) 1000000)), ((mkRat (291399) 1000000), (mkRat (720183) 1000000)), ((mkRat (306971) 1000000), (mkRat (216877) 250000)), ((mkRat (62253) 500000), (mkRat (128389) 250000)), ((mkRat (27531) 31250), 1), ((mkRat (255653) 500000), (mkRat (220387) 250000)), ((mkRat (152319) 200000), (mkRat (220151) 250000)), ((mkRat (88543) 125000), 1), ((mkRat (391917) 1000000), (mkRat (764087) 1000000)), ((mkRat (455817) 1000000), (mkRat (808727) 1000000))]
theorem bittt_node_rmpppmmmmppppmStage1Cut16_checked : fastRefineBox (bittt_node_rmpppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage1CutBox15 bittt_node_rmpppmmmmppppmStage1CutData16 = some bittt_node_rmpppmmmmppppmStage1CutBox16 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1.coordinate.updates = some bittt_node_rmpppmmmmppppmStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmppppmStage1CutData1 ++ (bittt_node_rmpppmmmmppppmStage1CutData2 ++ (bittt_node_rmpppmmmmppppmStage1CutData3 ++ (bittt_node_rmpppmmmmppppmStage1CutData4 ++ (bittt_node_rmpppmmmmppppmStage1CutData5 ++ (bittt_node_rmpppmmmmppppmStage1CutData6 ++ (bittt_node_rmpppmmmmppppmStage1CutData7 ++ (bittt_node_rmpppmmmmppppmStage1CutData8 ++ (bittt_node_rmpppmmmmppppmStage1CutData9 ++ (bittt_node_rmpppmmmmppppmStage1CutData10 ++ (bittt_node_rmpppmmmmppppmStage1CutData11 ++ (bittt_node_rmpppmmmmppppmStage1CutData12 ++ (bittt_node_rmpppmmmmppppmStage1CutData13 ++ (bittt_node_rmpppmmmmppppmStage1CutData14 ++ (bittt_node_rmpppmmmmppppmStage1CutData15 ++ (bittt_node_rmpppmmmmppppmStage1CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmppppmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmppppmStage1CutBox16 = bittt_node_rmpppmmmmppppmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage1Input updates = some bittt_node_rmpppmmmmppppmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage1Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage1Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage1Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage1Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage1Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage1Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage1Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage1Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage1Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage1Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage1Cut14_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppmStage1Cut15_checked (bittt_node_rmpppmmmmppppmStage1Cut16_checked)))))))))))))))))

theorem bittt_node_rmpppmmmmppppmStage1Coordinate_checked :
    bittt_node_rmpppmmmmppppmStage1.coordinate.check .bittt bittt_node_rmpppmmmmppppmStage1Input bittt_node_rmpppmmmmppppmStage1Facts5 bittt_node_rmpppmmmmppppmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmppppmStage1Factors_checked bittt_node_rmpppmmmmppppmStage1Cuts_checked

theorem bittt_node_rmpppmmmmppppmStage1_checked : bittt_node_rmpppmmmmppppmStage1.check .bittt bittt_node_rmpppmmmmppppmStage1Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmppppmStage1Signs_checked bittt_node_rmpppmmmmppppmStage1Area_checked (bittt_node_rmpppmmmmppppmStage1Records_eq ▸ bittt_node_rmpppmmmmppppmStage1Coordinate_checked)

def bittt_node_rmpppmmmmppppmEndInput : Box := [((mkRat (788061) 1000000), (mkRat (486951) 500000)), ((mkRat (320531) 1000000), (mkRat (905997) 1000000)), ((mkRat (1283) 12500), (mkRat (400783) 1000000)), ((mkRat (95481) 1000000), (mkRat (131769) 500000)), ((mkRat (120823) 1000000), (mkRat (534667) 1000000)), ((mkRat (291399) 1000000), (mkRat (720183) 1000000)), ((mkRat (306971) 1000000), (mkRat (216877) 250000)), ((mkRat (62253) 500000), (mkRat (128389) 250000)), ((mkRat (27531) 31250), 1), ((mkRat (255653) 500000), (mkRat (220387) 250000)), ((mkRat (152319) 200000), (mkRat (220151) 250000)), ((mkRat (88543) 125000), 1), ((mkRat (391917) 1000000), (mkRat (764087) 1000000)), ((mkRat (455817) 1000000), (mkRat (808727) 1000000))]

def bittt_node_rmpppmmmmppppmEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmpppmmmmppppmEndSignData1 : List SignStep := (bittt_node_rmpppmmmmppppmEnd.signs.drop 0).take 8
def bittt_node_rmpppmmmmppppmEndFacts1 : List SFact := bittt_node_rmpppmmmmppppmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppmEndFacts0
theorem bittt_node_rmpppmmmmppppmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts0 bittt_node_rmpppmmmmppppmEndSignData1 = some bittt_node_rmpppmmmmppppmEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmEndSignData2 : List SignStep := (bittt_node_rmpppmmmmppppmEnd.signs.drop 8).take 8
def bittt_node_rmpppmmmmppppmEndFacts2 : List SFact := bittt_node_rmpppmmmmppppmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppmEndFacts1
theorem bittt_node_rmpppmmmmppppmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts1 bittt_node_rmpppmmmmppppmEndSignData2 = some bittt_node_rmpppmmmmppppmEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmEndSignData3 : List SignStep := (bittt_node_rmpppmmmmppppmEnd.signs.drop 16).take 8
def bittt_node_rmpppmmmmppppmEndFacts3 : List SFact := bittt_node_rmpppmmmmppppmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppmEndFacts2
theorem bittt_node_rmpppmmmmppppmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts2 bittt_node_rmpppmmmmppppmEndSignData3 = some bittt_node_rmpppmmmmppppmEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmEndSignData4 : List SignStep := (bittt_node_rmpppmmmmppppmEnd.signs.drop 24).take 8
def bittt_node_rmpppmmmmppppmEndFacts4 : List SFact := bittt_node_rmpppmmmmppppmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppmEndFacts3
theorem bittt_node_rmpppmmmmppppmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts3 bittt_node_rmpppmmmmppppmEndSignData4 = some bittt_node_rmpppmmmmppppmEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmmmppppmEndSignData5 : List SignStep := (bittt_node_rmpppmmmmppppmEnd.signs.drop 32).take 7
def bittt_node_rmpppmmmmppppmEndFacts5 : List SFact := bittt_node_rmpppmmmmppppmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppmEndFacts4
theorem bittt_node_rmpppmmmmppppmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts4 bittt_node_rmpppmmmmppppmEndSignData5 = some bittt_node_rmpppmmmmppppmEndFacts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts0 bittt_node_rmpppmmmmppppmEnd.signs = some bittt_node_rmpppmmmmppppmEndFacts5 := by
  let chunks := bittt_node_rmpppmmmmppppmEndSignData1 ++ (bittt_node_rmpppmmmmppppmEndSignData2 ++ (bittt_node_rmpppmmmmppppmEndSignData3 ++ (bittt_node_rmpppmmmmppppmEndSignData4 ++ (bittt_node_rmpppmmmmppppmEndSignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmppppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts0 steps = some bittt_node_rmpppmmmmppppmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmppppmEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmmmppppmEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmmmppppmEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmmmppppmEndSigns4_checked (bittt_node_rmpppmmmmppppmEndSigns5_checked)))))

theorem bittt_node_rmpppmmmmppppmEndSeeds0_checked :
    (listSlice bittt_node_rmpppmmmmppppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndSeeds1_checked :
    (listSlice bittt_node_rmpppmmmmppppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndSeeds2_checked :
    (listSlice bittt_node_rmpppmmmmppppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndSeeds3_checked :
    (listSlice bittt_node_rmpppmmmmppppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndSeeds4_checked :
    (listSlice bittt_node_rmpppmmmmppppmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndSeeds5_checked :
    (listSlice bittt_node_rmpppmmmmppppmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndSeeds_checked : bittt_node_rmpppmmmmppppmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppppmEndSeeds0_checked, bittt_node_rmpppmmmmppppmEndSeeds1_checked, bittt_node_rmpppmmmmppppmEndSeeds2_checked, bittt_node_rmpppmmmmppppmEndSeeds3_checked, bittt_node_rmpppmmmmppppmEndSeeds4_checked, bittt_node_rmpppmmmmppppmEndSeeds5_checked]

def bittt_node_rmpppmmmmppppmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (788061) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨19, true, ((mkRat (308854502937) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (447189224873) 500000000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (88853221767) 250000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (441176145147) 500000000000))⟩,
    ⟨13, false, ((mkRat (486951) 500000))⟩,
    ⟨14, false, ((mkRat (64165046319) 250000000000))⟩,
    ⟨17, false, ((mkRat (486951) 500000))⟩,
    ⟨18, false, ((mkRat (107202749601) 125000000000))⟩,
    ⟨24, false, ((mkRat (905997) 1000000))⟩,
    ⟨34, false, ((mkRat (12377497877) 12500000000))⟩,
    ⟨35, false, ((mkRat (8847271591) 12500000000))⟩,
    ⟨37, false, ((mkRat (618064829) 781250000))⟩,
    ⟨47, false, ((mkRat (475589995907) 500000000000))⟩,
    ⟨48, false, ((mkRat (101621325817) 125000000000))⟩,
    ⟨137, false, ((mkRat (194727) 250000))⟩,
    ⟨348, false, ((mkRat (8806724691) 12500000000))⟩,
    ⟨19, false, ((mkRat (335811) 500000))⟩,
    ⟨49, false, ((mkRat (626971) 1000000))⟩,
    ⟨15, true, ((mkRat (50109) 500000))⟩,
    ⟨135, true, ((mkRat (459) 4000))⟩,
    ⟨134, true, ((mkRat (122001) 1000000))⟩,
    ⟨345, true, ((mkRat (14033) 100000))⟩,
    ⟨136, true, ((mkRat (59313) 500000))⟩,
    ⟨346, true, ((mkRat (135957) 1000000))⟩,
    ⟨134, true, ((mkRat (7323) 50000))⟩,
    ⟨348, true, ((mkRat (29101) 100000))⟩,
    ⟨78, true, ((mkRat (138523) 1000000))⟩,
    ⟨135, true, ((mkRat (29817) 200000))⟩,
    ⟨189, true, ((mkRat (27899) 250000))⟩,
    ⟨79, true, ((mkRat (43293) 250000))⟩,
    ⟨379, true, ((mkRat (2001) 20000))⟩,
    ⟨489, true, ((mkRat (112301) 1000000))⟩,
    ⟨479, true, ((mkRat (2603) 25000))⟩,
    ⟨389, true, ((mkRat (29533) 200000))⟩,
    ⟨16, false, ((mkRat (190569) 250000))⟩,
    ⟨38, true, ((mkRat (372417) 1000000))⟩,
    ⟨347, true, ((mkRat (29717) 100000))⟩,
    ⟨459, true, ((mkRat (1898) 15625))⟩,
    ⟨345, true, ((mkRat (28721) 125000))⟩,
    ⟨489, true, ((mkRat (15039) 100000))⟩,
    ⟨35, false, ((mkRat (83429) 125000))⟩,
    ⟨136, true, ((mkRat (130581) 1000000))⟩,
    ⟨346, true, ((mkRat (78319) 500000))⟩,
    ⟨49, false, ((mkRat (569581) 1000000))⟩,
    ⟨379, true, ((mkRat (150763) 1000000))⟩,
    ⟨16, false, ((mkRat (750321) 1000000))⟩,
    ⟨49, true, ((mkRat (19217) 62500))⟩,
    ⟨123, true, ((mkRat (316581) 1000000))⟩,
    ⟨347, true, ((mkRat (347883) 1000000))⟩,
    ⟨348, true, ((mkRat (78211) 200000))⟩,
    ⟨134, true, ((mkRat (161217) 1000000))⟩,
    ⟨78, true, ((mkRat (4399) 31250))⟩,
    ⟨135, true, ((mkRat (152943) 1000000))⟩,
    ⟨79, true, ((mkRat (182561) 1000000))⟩,
    ⟨456, true, ((mkRat (109681) 1000000))⟩,
    ⟨479, true, ((mkRat (52569) 500000))⟩,
    ⟨389, true, ((mkRat (41393) 250000))⟩,
    ⟨37, true, ((mkRat (291081) 1000000))⟩,
    ⟨38, true, ((mkRat (236231) 500000))⟩,
    ⟨46, true, ((mkRat (295681) 1000000))⟩,
    ⟨347, true, ((mkRat (348901) 1000000))⟩,
    ⟨348, true, ((mkRat (204481) 500000))⟩,
    ⟨459, true, ((mkRat (3167) 25000))⟩,
    ⟨345, true, ((mkRat (124323) 500000))⟩,
    ⟨35, false, ((mkRat (324277) 500000))⟩,
    ⟨136, true, ((mkRat (16867) 125000))⟩,
    ⟨346, true, ((mkRat (32781) 200000))⟩,
    ⟨379, true, ((mkRat (39729) 250000))⟩,
    ⟨16, false, ((mkRat (372983) 500000))⟩,
    ⟨49, true, ((mkRat (7817) 25000))⟩,
    ⟨123, true, ((mkRat (40117) 125000))⟩,
    ⟨347, true, ((mkRat (178527) 500000))⟩,
    ⟨78, true, ((mkRat (76987) 500000))⟩,
    ⟨135, true, ((mkRat (15339) 100000))⟩,
    ⟨79, true, ((mkRat (37103) 200000))⟩,
    ⟨479, true, ((mkRat (52729) 500000))⟩,
    ⟨389, true, ((mkRat (168379) 1000000))⟩,
    ⟨37, true, ((mkRat (75063) 250000))⟩,
    ⟨38, true, ((mkRat (490369) 1000000))⟩,
    ⟨347, true, ((mkRat (178687) 500000))⟩,
    ⟨348, true, ((mkRat (411769) 1000000))⟩,
    ⟨459, true, ((mkRat (127599) 1000000))⟩,
    ⟨345, true, ((mkRat (252981) 1000000))⟩,
    ⟨35, false, ((mkRat (644219) 1000000))⟩,
    ⟨136, true, ((mkRat (33977) 250000))⟩,
    ⟨346, true, ((mkRat (165633) 1000000))⟩,
    ⟨379, true, ((mkRat (80791) 500000))⟩,
    ⟨16, false, ((mkRat (372497) 500000))⟩,
    ⟨49, true, ((mkRat (313599) 1000000))⟩,
    ⟨123, true, ((mkRat (80477) 250000))⟩,
    ⟨347, true, ((mkRat (9001) 25000))⟩,
    ⟨78, true, ((mkRat (78169) 500000))⟩,
    ⟨135, true, ((mkRat (15349) 100000))⟩,
    ⟨79, true, ((mkRat (186221) 1000000))⟩,
    ⟨479, true, ((mkRat (21107) 200000))⟩,
    ⟨389, true, ((mkRat (170121) 1000000))⟩,
    ⟨37, true, ((mkRat (151619) 500000))⟩,
    ⟨38, true, ((mkRat (61647) 125000))⟩,
    ⟨347, true, ((mkRat (360117) 1000000))⟩,
    ⟨348, true, ((mkRat (413511) 1000000))⟩,
    ⟨459, true, ((mkRat (127767) 1000000))⟩,
    ⟨345, true, ((mkRat (253333) 1000000))⟩,
    ⟨35, false, ((mkRat (643867) 1000000))⟩,
    ⟨16, false, ((mkRat (46477) 62500))⟩,
    ⟨136, true, ((mkRat (135997) 1000000))⟩,
    ⟨346, true, ((mkRat (6631) 40000))⟩,
    ⟨379, true, ((mkRat (10153) 62500))⟩,
    ⟨49, true, ((mkRat (313767) 1000000))⟩,
    ⟨123, true, ((mkRat (321997) 1000000))⟩,
    ⟨347, true, ((mkRat (360983) 1000000))⟩,
    ⟨78, true, ((mkRat (39177) 250000))⟩,
    ⟨135, true, ((mkRat (153499) 1000000))⟩,
    ⟨79, true, ((mkRat (37279) 200000))⟩,
    ⟨479, true, ((mkRat (52777) 500000))⟩,
    ⟨389, true, ((mkRat (34137) 200000))⟩,
    ⟨37, true, ((mkRat (304181) 1000000))⟩,
    ⟨38, true, ((mkRat (247459) 500000))⟩,
    ⟨347, true, ((mkRat (180501) 500000))⟩,
    ⟨348, true, ((mkRat (16563) 40000))⟩,
    ⟨459, true, ((mkRat (25559) 200000))⟩,
    ⟨345, true, ((mkRat (253521) 1000000))⟩,
    ⟨35, false, ((mkRat (643679) 1000000))⟩,
    ⟨16, false, ((mkRat (185873) 250000))⟩,
    ⟨136, true, ((mkRat (68019) 500000))⟩,
    ⟨346, true, ((mkRat (3317) 20000))⟩,
    ⟨379, true, ((mkRat (40681) 250000))⟩,
    ⟨49, true, ((mkRat (62759) 200000))⟩,
    ⟨123, true, ((mkRat (161019) 500000))⟩,
    ⟨347, true, ((mkRat (180639) 500000))⟩,
    ⟨78, true, ((mkRat (78469) 500000))⟩,
    ⟨135, true, ((mkRat (153503) 1000000))⟩,
    ⟨79, true, ((mkRat (5827) 31250))⟩,
    ⟨479, true, ((mkRat (105561) 1000000))⟩,
    ⟨37, true, ((mkRat (76119) 250000))⟩,
    ⟨38, true, ((mkRat (247741) 500000))⟩,
    ⟨347, true, ((mkRat (72257) 200000))⟩,
    ⟨459, true, ((mkRat (639) 5000))⟩,
    ⟨345, true, ((mkRat (253549) 1000000))⟩,
    ⟨35, false, ((mkRat (643651) 1000000))⟩,
    ⟨136, true, ((mkRat (34011) 250000))⟩,
    ⟨379, true, ((mkRat (162811) 1000000))⟩,
    ⟨49, true, ((mkRat (1569) 5000))⟩,
    ⟨123, true, ((mkRat (80511) 250000))⟩,
    ⟨347, true, ((mkRat (90343) 250000))⟩,
    ⟨78, true, ((mkRat (157013) 1000000))⟩,
    ⟨135, true, ((mkRat (4797) 31250))⟩,
    ⟨79, true, ((mkRat (93243) 500000))⟩,
    ⟨479, true, ((mkRat (26391) 250000))⟩,
    ⟨389, true, ((mkRat (170919) 1000000))⟩,
    ⟨37, true, ((mkRat (30457) 100000))⟩,
    ⟨347, true, ((mkRat (2891) 8000))⟩,
    ⟨348, true, ((mkRat (414309) 1000000))⟩,
    ⟨459, true, ((mkRat (127801) 1000000))⟩,
    ⟨379, true, ((mkRat (81419) 500000))⟩,
    ⟨49, true, ((mkRat (313801) 1000000))⟩,
    ⟨347, true, ((mkRat (180701) 500000))⟩,
    ⟨37, true, ((mkRat (1523) 5000))⟩,
    ⟨38, true, ((mkRat (123929) 250000))⟩,
    ⟨459, true, ((mkRat (63901) 500000))⟩,
    ⟨379, true, ((mkRat (162847) 1000000))⟩,
    ⟨49, true, ((mkRat (156901) 500000))⟩,
    ⟨347, true, ((mkRat (361411) 1000000))⟩,
    ⟨78, true, ((mkRat (39261) 250000))⟩,
    ⟨79, true, ((mkRat (37299) 200000))⟩,
    ⟨479, true, ((mkRat (21113) 200000))⟩,
    ⟨37, true, ((mkRat (304609) 1000000))⟩,
    ⟨347, true, ((mkRat (90353) 250000))⟩,
    ⟨379, true, ((mkRat (3257) 20000))⟩,
    ⟨347, true, ((mkRat (72283) 200000))⟩,
    ⟨37, true, ((mkRat (304613) 1000000))⟩]
theorem bittt_node_rmpppmmmmppppmEndRecords_eq : bittt_node_rmpppmmmmppppmEndRecords = bittt_node_rmpppmmmmppppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmppppmEndArea0_checked :
    bittt_node_rmpppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 bittt_node_rmpppmmmmppppmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndArea1_checked :
    bittt_node_rmpppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 bittt_node_rmpppmmmmppppmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndArea2_checked :
    bittt_node_rmpppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 bittt_node_rmpppmmmmppppmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndArea3_checked :
    bittt_node_rmpppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 bittt_node_rmpppmmmmppppmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndArea4_checked :
    bittt_node_rmpppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 bittt_node_rmpppmmmmppppmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndArea5_checked :
    bittt_node_rmpppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 bittt_node_rmpppmmmmppppmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndArea6_checked :
    bittt_node_rmpppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 bittt_node_rmpppmmmmppppmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndArea7_checked :
    bittt_node_rmpppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 bittt_node_rmpppmmmmppppmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndArea8_checked :
    bittt_node_rmpppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 bittt_node_rmpppmmmmppppmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndArea9_checked :
    bittt_node_rmpppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 bittt_node_rmpppmmmmppppmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndArea10_checked :
    bittt_node_rmpppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 bittt_node_rmpppmmmmppppmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndArea11_checked :
    bittt_node_rmpppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 bittt_node_rmpppmmmmppppmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndArea12_checked :
    bittt_node_rmpppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 bittt_node_rmpppmmmmppppmEndRecords (144,10) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppmEndArea_checked :
    bittt_node_rmpppmmmmppppmEnd.area.check .bittt bittt_node_rmpppmmmmppppmEndInput bittt_node_rmpppmmmmppppmEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmppppmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 10)] bittt_node_rmpppmmmmppppmEndRecords_eq (by decide +kernel) bittt_node_rmpppmmmmppppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppppmEndArea0_checked, bittt_node_rmpppmmmmppppmEndArea1_checked, bittt_node_rmpppmmmmppppmEndArea2_checked, bittt_node_rmpppmmmmppppmEndArea3_checked, bittt_node_rmpppmmmmppppmEndArea4_checked, bittt_node_rmpppmmmmppppmEndArea5_checked, bittt_node_rmpppmmmmppppmEndArea6_checked, bittt_node_rmpppmmmmppppmEndArea7_checked, bittt_node_rmpppmmmmppppmEndArea8_checked, bittt_node_rmpppmmmmppppmEndArea9_checked, bittt_node_rmpppmmmmppppmEndArea10_checked, bittt_node_rmpppmmmmppppmEndArea11_checked, bittt_node_rmpppmmmmppppmEndArea12_checked]

theorem bittt_node_rmpppmmmmppppmEnd_checked : bittt_node_rmpppmmmmppppmEnd.check .bittt bittt_node_rmpppmmmmppppmEndInput (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rmpppmmmmppppmEndSigns_checked bittt_node_rmpppmmmmppppmEndArea_checked
  rw [← bittt_node_rmpppmmmmppppmEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmmmmppppm : Branch :=
  .refine bittt_node_rmpppmmmmppppmStage0 (.refine bittt_node_rmpppmmmmppppmStage1 (.weighted bittt_node_rmpppmmmmppppmEnd))

theorem bittt_node_rmpppmmmmppppm_checked : bittt_node_rmpppmmmmppppm.check .bittt [((mkRat (347) 500), 1), ((mkRat (310337) 1000000), (mkRat (976229) 1000000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (3877) 12500)), ((mkRat (15001) 125000), (mkRat (599717) 1000000)), ((mkRat (4538) 15625), (mkRat (390903) 500000)), ((mkRat (150231) 500000), (mkRat (907) 1000)), ((mkRat (121623) 1000000), (mkRat (589537) 1000000)), ((mkRat (797251) 1000000), 1), ((mkRat (467733) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (440903) 500000)), ((mkRat (121133) 200000), 1), ((mkRat (345839) 1000000), (mkRat (799961) 1000000)), ((mkRat (49653) 125000), (mkRat (864609) 1000000))] (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  change bittt_node_rmpppmmmmppppmStage0.check .bittt bittt_node_rmpppmmmmppppmStage0Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) && (bittt_node_rmpppmmmmppppmStage1.check .bittt bittt_node_rmpppmmmmppppmStage1Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) && (bittt_node_rmpppmmmmppppmEnd.check .bittt bittt_node_rmpppmmmmppppmEndInput (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true
  rw [bittt_node_rmpppmmmmppppmStage0_checked, bittt_node_rmpppmmmmppppmStage1_checked, bittt_node_rmpppmmmmppppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
