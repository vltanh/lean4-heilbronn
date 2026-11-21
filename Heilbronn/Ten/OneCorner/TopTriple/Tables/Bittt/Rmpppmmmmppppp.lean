module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmmppppp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmpppppStage0 : Stage :=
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
    .support ⟨(6, 7, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 5, .triangle (0, 1, 2), 5, true⟩,
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (310337) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (2480602627) 2834375000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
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
    (.cost (1, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (976229) 1000000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (3877) 12500))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 2, 4) true .box, ((mkRat (976229) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (30973139) 31250000))),
    (.cap (0, 3, 5) true .box, ((mkRat (6018543421) 7812500000))),
    (.cap (0, 3, 7) true .box, ((mkRat (25192365023) 31250000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (956500831) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (165095831) 200000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (256988557) 500000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (384143717) 781250000))),
    (.cap (1, 4, 7) false .box, ((mkRat (4702237159) 12500000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (743076549) 2500000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (11150956019) 15625000000)))], #[⟨.relation (.fan (1, 4, 7) 9), [52, 38, 28], ⟨areaIndex (1, 4, 9), false, ((mkRat (190179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 10, 5, 7, 45], ⟨areaIndex (0, 2, 5), true, ((mkRat (24021) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 11, 5, 9, 45], ⟨areaIndex (0, 2, 7), true, ((mkRat (38119) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 17, 9, 12, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (11501) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 7⟩), [23, 1, 25, 0, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (8091) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [59, 7, 22, 6, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (68913) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [32, 0, 59, 9, 45], ⟨areaIndex (1, 3, 7), true, ((mkRat (50459) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 22, 8, 46], ⟨areaIndex (1, 3, 6), true, ((mkRat (95007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [60, 8, 34, 6, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (122291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [32, 1, 25, 6, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (35301) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [32, 12, 37, 6, 48], ⟨areaIndex (3, 4, 8), true, ((mkRat (11501) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [37, 13, 38, 12, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (23651) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [32, 28, 38, 61, 52], ⟨areaIndex (3, 7, 9), true, ((mkRat (32837) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [19, 10, 29, 1, 20, 6, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (136531) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [25, 15, 38, 2, 28, 10, 55], ⟨areaIndex (0, 5, 7), true, ((mkRat (227391) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [65, 2, 12, 68, 58, 24, 45], ⟨areaIndex (1, 5, 8), true, ((mkRat (149557) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [64, 56, 6, 20, 1, 29, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (67237) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [64, 14, 6, 27, 1, 34, 41], ⟨areaIndex (4, 5, 6), true, ((mkRat (23261) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 38, 6, 28, 1, 67, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (64327) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 39, 32, 18, 9, 66, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (27963) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [20, 56, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (70521) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [62, 8, 41], ⟨areaIndex (0, 1, 6), false, ((mkRat (811993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [25, 48, 42], ⟨areaIndex (0, 1, 7), false, ((mkRat (987661) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [71, 56, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (161779) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [72, 10, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (60461) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [30, 21, 62], ⟨areaIndex (1, 2, 3), true, ((mkRat (281007) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 67, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (79337) 250000))⟩⟩,
    ⟨.relation (.quad (1, 7, 8, 4) [9] false), [53], ⟨areaIndex (1, 7, 8), true, ((mkRat (151769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [41, 68, 7, 2, 11, 25, 81], ⟨areaIndex (4, 5, 7), true, ((mkRat (169613) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 68, 7, 2, 13, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (59197) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [76, 27, 14, 2, 6, 64, 63], ⟨areaIndex (3, 4, 5), true, ((mkRat (11343) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [45, 85, 10, 7, 4, 78], ⟨areaIndex (0, 2, 5), true, ((mkRat (19961) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [45, 85, 10, 7, 45], ⟨areaIndex (0, 3, 5), false, ((mkRat (671281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [87, 34, 14, 8, 0, 68], ⟨areaIndex (1, 3, 6), true, ((mkRat (57531) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [87, 34, 14, 8, 13, 33, 84], ⟨areaIndex (4, 6, 9), true, ((mkRat (61143) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [48, 83, 69, 10, 45, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (155411) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 1, false⟩, [52, 38, 28, 26, 42, 77], ⟨areaIndex (0, 1, 9), false, ((mkRat (143999) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [52, 38, 28, 26, 75, 78, 57], ⟨areaIndex (0, 2, 9), true, ((mkRat (226813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [52, 38, 28, 26, 0, 6, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (528987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 4, false⟩, [52, 38, 28, 26, 1, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (115143) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [52, 38, 28, 26, 3, 79, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (23841) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [52, 38, 28, 26, 61, 81], ⟨areaIndex (3, 7, 9), true, ((mkRat (35207) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [54, 66, 74, 33, 68, 24, 70], ⟨areaIndex (1, 5, 9), true, ((mkRat (5307) 50000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (176212869163) 226750000000))⟩, ⟨.seed (.cost (1, 2, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (384143717) 781250000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1156) 625)⟩, [80, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (202919) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [91, 97, 15], ⟨areaIndex (0, 1, 5), false, ((mkRat (47107) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [71, 86, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (327279) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [84, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (152197) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 21, 88], ⟨areaIndex (1, 2, 3), true, ((mkRat (150531) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 96, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (81707) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 11, 100, 9, 45], ⟨areaIndex (0, 2, 7), true, ((mkRat (31449) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [100, 15, 92, 10, 94], ⟨areaIndex (0, 2, 5), true, ((mkRat (111883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 95, 79, 15, 94], ⟨areaIndex (0, 5, 6), true, ((mkRat (49777) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 68, 8, 90], ⟨areaIndex (1, 3, 6), true, ((mkRat (497) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [103, 1, 25, 6, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (143529) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [38, 1, 25, 101, 48], ⟨areaIndex (1, 4, 9), true, ((mkRat (9783) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 73, 38, 93, 94], ⟨areaIndex (3, 7, 9), true, ((mkRat (171759) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [102, 10, 29, 1, 20, 6, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (138633) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [108, 105, 6, 20, 1, 29, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (2179) 15625))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [108, 106, 6, 27, 1, 34, 41], ⟨areaIndex (4, 5, 6), true, ((mkRat (59309) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 38, 6, 28, 1, 110, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (329279) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [20, 105, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (297883) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [107, 8, 41], ⟨areaIndex (0, 1, 6), false, ((mkRat (3131) 4000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [27, 2, 106], ⟨areaIndex (0, 1, 6), true, ((mkRat (142777) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [112, 105, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (344339) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 8, 106], ⟨areaIndex (0, 3, 5), true, ((mkRat (142777) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [113, 10, 106], ⟨areaIndex (0, 4, 6), true, ((mkRat (77793) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 101, 114], ⟨areaIndex (0, 4, 7), true, ((mkRat (726673) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [30, 21, 107], ⟨areaIndex (1, 2, 3), true, ((mkRat (1241) 4000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [38, 109, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (28383) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 110, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (357759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [40, 20, 105, 2, 6, 108, 98], ⟨areaIndex (3, 4, 5), true, ((mkRat (55321) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [41, 111, 119, 2, 121, 123, 124], ⟨areaIndex (4, 5, 7), true, ((mkRat (176049) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [116, 27, 106, 2, 101, 109, 89], ⟨areaIndex (4, 5, 9), true, ((mkRat (125277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [45, 125, 10, 119, 45], ⟨areaIndex (0, 3, 5), false, ((mkRat (19423) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [128, 34, 106, 8, 41, 99], ⟨areaIndex (0, 1, 6), false, ((mkRat (757131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [128, 34, 106, 8, 6, 125], ⟨areaIndex (3, 4, 6), true, ((mkRat (172341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [128, 34, 106, 8, 121, 124, 126], ⟨areaIndex (4, 6, 7), true, ((mkRat (102263) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [128, 34, 106, 8, 101, 33, 127], ⟨areaIndex (4, 6, 9), true, ((mkRat (6473) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [48, 126, 69, 10, 45, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (304153) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [48, 38, 114, 101, 1, 123], ⟨areaIndex (1, 4, 9), true, ((mkRat (99367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, false⟩, [94, 127, 15, 10, 42, 91], ⟨areaIndex (0, 1, 5), false, ((mkRat (73129) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [94, 127, 15, 10, 118, 92], ⟨areaIndex (0, 2, 5), true, ((mkRat (1802) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 6, false⟩, [94, 127, 15, 10, 120, 95], ⟨areaIndex (0, 5, 6), true, ((mkRat (20269) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [52, 38, 28, 134, 115, 118, 104], ⟨areaIndex (0, 2, 9), true, ((mkRat (238267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [52, 38, 28, 134, 117, 120, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (9727) 50000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (176212869163) 226750000000))⟩, ⟨.seed (.cost (1, 2, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (384143717) 781250000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1156) 625)⟩, [122, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (56009) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [112, 136, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (43473) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [45, 130, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (3629) 5000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [113, 10, 137], ⟨areaIndex (0, 4, 6), true, ((mkRat (312963) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [127, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (311277) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 134, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (285367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 121, 141, 9, 45], ⟨areaIndex (0, 2, 7), true, ((mkRat (166083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [141, 15, 138, 10, 94], ⟨areaIndex (0, 2, 5), true, ((mkRat (118337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 139, 143, 15, 94], ⟨areaIndex (0, 5, 6), true, ((mkRat (25619) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 111, 8, 133], ⟨areaIndex (1, 3, 6), true, ((mkRat (25459) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [124, 1, 145, 6, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (295891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [38, 1, 145, 144, 48], ⟨areaIndex (1, 4, 9), true, ((mkRat (10191) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 114, 38, 93, 94], ⟨areaIndex (3, 7, 9), true, ((mkRat (173303) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 149, 10, 142], ⟨areaIndex (1, 3, 5), true, ((mkRat (8773) 62500))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [145, 15, 38, 2, 28, 10, 55], ⟨areaIndex (0, 5, 7), true, ((mkRat (28813) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [150, 147, 6, 20, 1, 29, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (71177) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [150, 148, 6, 27, 1, 34, 41], ⟨areaIndex (4, 5, 6), true, ((mkRat (60181) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 38, 6, 28, 1, 152, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (329571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [20, 147, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (304337) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [145, 48, 42], ⟨areaIndex (0, 1, 7), false, ((mkRat (490647) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [27, 2, 148], ⟨areaIndex (0, 1, 6), true, ((mkRat (72119) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [155, 147, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (353691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 8, 148], ⟨areaIndex (0, 3, 5), true, ((mkRat (72119) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [156, 10, 148], ⟨areaIndex (0, 4, 6), true, ((mkRat (157919) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 144, 157], ⟨areaIndex (0, 4, 7), true, ((mkRat (91731) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [30, 21, 149], ⟨areaIndex (1, 2, 3), true, ((mkRat (62659) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [38, 151, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (28791) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 152, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (359303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [40, 20, 147, 2, 6, 150, 140], ⟨areaIndex (3, 4, 5), true, ((mkRat (294777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [129, 27, 148, 2, 164, 166, 131], ⟨areaIndex (4, 5, 7), true, ((mkRat (71513) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [129, 27, 148, 2, 144, 151, 132], ⟨areaIndex (4, 5, 9), true, ((mkRat (131011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [45, 168, 10, 162, 45], ⟨areaIndex (0, 3, 5), false, ((mkRat (150841) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [171, 34, 148, 8, 41, 135], ⟨areaIndex (0, 1, 6), false, ((mkRat (93511) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [171, 34, 148, 8, 6, 168], ⟨areaIndex (3, 4, 6), true, ((mkRat (180333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [171, 34, 148, 8, 164, 167, 169], ⟨areaIndex (4, 6, 7), true, ((mkRat (207929) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [171, 34, 148, 8, 144, 33, 170], ⟨areaIndex (4, 6, 9), true, ((mkRat (132503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [48, 169, 154, 10, 45, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (602641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [48, 38, 157, 144, 1, 166], ⟨areaIndex (1, 4, 9), true, ((mkRat (102737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, false⟩, [94, 170, 15, 10, 42, 91], ⟨areaIndex (0, 1, 5), false, ((mkRat (179237) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [94, 170, 15, 10, 161, 138], ⟨areaIndex (0, 2, 5), true, ((mkRat (119529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 6, false⟩, [94, 170, 15, 10, 163, 139], ⟨areaIndex (0, 5, 6), true, ((mkRat (6441) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 1, false⟩, [52, 38, 28, 177, 42, 159], ⟨areaIndex (0, 1, 9), false, ((mkRat (572777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [52, 38, 28, 177, 158, 161, 146], ⟨areaIndex (0, 2, 9), true, ((mkRat (246643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [52, 38, 28, 177, 160, 163, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (3069) 15625))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (176212869163) 226750000000))⟩, ⟨.seed (.cost (1, 2, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (384143717) 781250000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1156) 625)⟩, [165, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (113117) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [155, 179, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (354883) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [45, 173, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (44863) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [156, 10, 180], ⟨areaIndex (0, 4, 6), true, ((mkRat (158209) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [170, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (317011) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 177, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (288737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 164, 185, 9, 45], ⟨areaIndex (0, 2, 7), true, ((mkRat (33751) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [185, 15, 182, 10, 94], ⟨areaIndex (0, 2, 5), true, ((mkRat (121461) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 183, 187, 15, 94], ⟨areaIndex (0, 5, 6), true, ((mkRat (1618) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 153, 8, 176], ⟨areaIndex (1, 3, 6), true, ((mkRat (3219) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [167, 1, 189, 6, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (2393) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [38, 1, 189, 188, 48], ⟨areaIndex (1, 4, 9), true, ((mkRat (104737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 157, 38, 93, 94], ⟨areaIndex (3, 7, 9), true, ((mkRat (86681) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 193, 10, 186], ⟨areaIndex (1, 3, 5), true, ((mkRat (142121) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [189, 15, 38, 2, 28, 10, 55], ⟨areaIndex (0, 5, 7), true, ((mkRat (29019) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [194, 191, 6, 20, 1, 29, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (143671) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [194, 192, 6, 27, 1, 34, 41], ⟨areaIndex (4, 5, 6), true, ((mkRat (15127) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 38, 6, 28, 1, 196, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (164791) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [20, 191, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (307461) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [189, 48, 42], ⟨areaIndex (0, 1, 7), false, ((mkRat (244481) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [27, 2, 192], ⟨areaIndex (0, 1, 6), true, ((mkRat (18097) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [199, 191, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (89533) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 8, 192], ⟨areaIndex (0, 3, 5), true, ((mkRat (18097) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [200, 10, 192], ⟨areaIndex (0, 4, 6), true, ((mkRat (4962) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 188, 201], ⟨areaIndex (0, 4, 7), true, ((mkRat (739593) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [30, 21, 193], ⟨areaIndex (1, 2, 3), true, ((mkRat (7869) 25000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [38, 195, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (290737) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 196, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (179681) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [40, 20, 191, 2, 6, 194, 184], ⟨areaIndex (3, 4, 5), true, ((mkRat (2377) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [172, 27, 192, 2, 208, 210, 174], ⟨areaIndex (4, 5, 7), true, ((mkRat (90523) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [172, 27, 192, 2, 188, 195, 175], ⟨areaIndex (4, 5, 9), true, ((mkRat (67289) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [45, 212, 10, 206, 45], ⟨areaIndex (0, 3, 5), false, ((mkRat (75127) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [215, 34, 192, 8, 41, 178], ⟨areaIndex (0, 1, 6), false, ((mkRat (372997) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [215, 34, 192, 8, 6, 212], ⟨areaIndex (3, 4, 6), true, ((mkRat (907) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [215, 34, 192, 8, 208, 211, 213], ⟨areaIndex (4, 6, 7), true, ((mkRat (20931) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [215, 34, 192, 8, 188, 33, 214], ⟨areaIndex (4, 6, 9), true, ((mkRat (8381) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [48, 213, 198, 10, 45, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (11959) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [48, 38, 201, 188, 1, 210], ⟨areaIndex (1, 4, 9), true, ((mkRat (527) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, false⟩, [94, 214, 15, 10, 42, 181], ⟨areaIndex (0, 1, 5), false, ((mkRat (70477) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [94, 214, 15, 10, 205, 182], ⟨areaIndex (0, 2, 5), true, ((mkRat (122117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 6, false⟩, [94, 214, 15, 10, 207, 183], ⟨areaIndex (0, 5, 6), true, ((mkRat (20757) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 1, false⟩, [52, 38, 28, 221, 42, 203], ⟨areaIndex (0, 1, 9), false, ((mkRat (571073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [52, 38, 28, 221, 202, 205, 190], ⟨areaIndex (0, 2, 9), true, ((mkRat (31233) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [52, 38, 28, 221, 204, 207, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (19711) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (176212869163) 226750000000))⟩, ⟨.seed (.cost (1, 2, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (384143717) 781250000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1156) 625)⟩, [209, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (56823) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [199, 223, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (89697) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [45, 217, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (716741) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [200, 10, 224], ⟨areaIndex (0, 4, 6), true, ((mkRat (317801) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [214, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (160289) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 221, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (1457) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 208, 229, 9, 45], ⟨areaIndex (0, 2, 7), true, ((mkRat (170393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [229, 15, 226, 10, 94], ⟨areaIndex (0, 2, 5), true, ((mkRat (1229) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 227, 231, 15, 94], ⟨areaIndex (0, 5, 6), true, ((mkRat (25993) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 197, 8, 220], ⟨areaIndex (1, 3, 6), true, ((mkRat (130043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [211, 1, 233, 6, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (301567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [38, 1, 233, 232, 48], ⟨areaIndex (1, 4, 9), true, ((mkRat (106707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 201, 38, 93, 94], ⟨areaIndex (3, 7, 9), true, ((mkRat (43341) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 237, 10, 230], ⟨areaIndex (1, 3, 5), true, ((mkRat (142499) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [233, 15, 38, 2, 28, 10, 55], ⟨areaIndex (0, 5, 7), true, ((mkRat (116727) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [238, 235, 6, 20, 1, 29, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (144401) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [238, 236, 6, 27, 1, 34, 41], ⟨areaIndex (4, 5, 6), true, ((mkRat (24279) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [20, 235, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (3089) 10000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [238, 45, 42], ⟨areaIndex (0, 1, 3), false, ((mkRat (499867) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [233, 48, 42], ⟨areaIndex (0, 1, 7), false, ((mkRat (975261) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [27, 2, 236], ⟨areaIndex (0, 1, 6), true, ((mkRat (72493) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [243, 235, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (360301) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [244, 10, 236], ⟨areaIndex (0, 4, 6), true, ((mkRat (318367) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 232, 201], ⟨areaIndex (0, 4, 7), true, ((mkRat (18579) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [30, 21, 237], ⟨areaIndex (1, 2, 3), true, ((mkRat (316043) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [38, 239, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (292707) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 240, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (89841) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [40, 20, 235, 2, 6, 238, 228], ⟨areaIndex (3, 4, 5), true, ((mkRat (298363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [216, 27, 236, 2, 251, 253, 218], ⟨areaIndex (4, 5, 7), true, ((mkRat (4557) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [216, 27, 236, 2, 232, 239, 219], ⟨areaIndex (4, 5, 9), true, ((mkRat (136783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [220, 34, 236, 8, 246, 222], ⟨areaIndex (0, 1, 6), false, ((mkRat (743561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [220, 34, 236, 8, 6, 255], ⟨areaIndex (3, 4, 6), true, ((mkRat (182523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [220, 34, 236, 8, 251, 254, 256], ⟨areaIndex (4, 6, 7), true, ((mkRat (52483) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [220, 34, 236, 8, 232, 33, 257], ⟨areaIndex (4, 6, 9), true, ((mkRat (27041) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [48, 256, 242, 10, 45, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (9303) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [48, 38, 201, 232, 1, 253], ⟨areaIndex (1, 4, 9), true, ((mkRat (21429) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, false⟩, [94, 257, 15, 10, 42, 225], ⟨areaIndex (0, 1, 5), false, ((mkRat (348789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [94, 257, 15, 10, 249, 226], ⟨areaIndex (0, 2, 5), true, ((mkRat (61603) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 6, false⟩, [94, 257, 15, 10, 250, 227], ⟨areaIndex (0, 5, 6), true, ((mkRat (52043) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 1, false⟩, [52, 38, 28, 263, 42, 247], ⟨areaIndex (0, 1, 9), false, ((mkRat (569727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [52, 38, 28, 263, 245, 249, 234], ⟨areaIndex (0, 2, 9), true, ((mkRat (3931) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [52, 38, 28, 263, 248, 250, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (197411) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (176212869163) 226750000000))⟩, ⟨.seed (.cost (1, 2, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (384143717) 781250000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1156) 625)⟩, [252, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (228219) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [243, 265, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (360607) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [45, 259, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (357809) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [244, 10, 266], ⟨areaIndex (0, 4, 6), true, ((mkRat (318481) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [257, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (322783) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 263, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (58629) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 251, 271, 9, 45], ⟨areaIndex (0, 2, 7), true, ((mkRat (4281) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [271, 15, 268, 10, 94], ⟨areaIndex (0, 2, 5), true, ((mkRat (24723) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 269, 273, 15, 94], ⟨areaIndex (0, 5, 6), true, ((mkRat (10417) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 241, 8, 262], ⟨areaIndex (1, 3, 6), true, ((mkRat (6533) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [254, 1, 275, 6, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (75791) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [38, 1, 275, 274, 48], ⟨areaIndex (1, 4, 9), true, ((mkRat (107967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [254, 12, 37, 6, 48], ⟨areaIndex (3, 4, 8), true, ((mkRat (172917) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 279, 10, 272], ⟨areaIndex (1, 3, 5), true, ((mkRat (142803) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [275, 15, 38, 2, 28, 10, 55], ⟨areaIndex (0, 5, 7), true, ((mkRat (58577) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [280, 277, 6, 20, 1, 29, 246], ⟨areaIndex (2, 4, 5), true, ((mkRat (144853) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [280, 278, 6, 27, 1, 34, 246], ⟨areaIndex (4, 5, 6), true, ((mkRat (60827) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [20, 277, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (61923) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [280, 45, 42], ⟨areaIndex (0, 1, 3), false, ((mkRat (998137) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [275, 48, 42], ⟨areaIndex (0, 1, 7), false, ((mkRat (243379) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [27, 2, 278], ⟨areaIndex (0, 1, 6), true, ((mkRat (29017) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [285, 277, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (90367) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [282, 6, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (395539) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [286, 10, 278], ⟨areaIndex (0, 4, 6), true, ((mkRat (39853) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 274, 201], ⟨areaIndex (0, 4, 7), true, ((mkRat (149073) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [30, 21, 279], ⟨areaIndex (1, 2, 3), true, ((mkRat (15833) 50000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [38, 281, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (293967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [40, 20, 277, 2, 6, 280, 270], ⟨areaIndex (3, 4, 5), true, ((mkRat (299341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [258, 27, 278, 2, 294, 296, 260], ⟨areaIndex (4, 5, 7), true, ((mkRat (366171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [258, 27, 278, 2, 274, 281, 261], ⟨areaIndex (4, 5, 9), true, ((mkRat (138241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [262, 34, 278, 8, 288, 264], ⟨areaIndex (0, 1, 6), false, ((mkRat (740801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [262, 34, 278, 8, 6, 297], ⟨areaIndex (3, 4, 6), true, ((mkRat (9173) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [262, 34, 278, 8, 294, 254, 298], ⟨areaIndex (4, 6, 7), true, ((mkRat (5259) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [262, 34, 278, 8, 274, 33, 299], ⟨areaIndex (4, 6, 9), true, ((mkRat (67979) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [48, 298, 284, 10, 45, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (593723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [48, 38, 201, 274, 1, 296], ⟨areaIndex (1, 4, 9), true, ((mkRat (21649) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, false⟩, [94, 299, 15, 10, 42, 267], ⟨areaIndex (0, 1, 5), false, ((mkRat (346311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [94, 299, 15, 10, 291, 268], ⟨areaIndex (0, 2, 5), true, ((mkRat (123789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 6, false⟩, [94, 299, 15, 10, 293, 269], ⟨areaIndex (0, 5, 6), true, ((mkRat (104239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 1, false⟩, [52, 38, 28, 305, 42, 289], ⟨areaIndex (0, 1, 9), false, ((mkRat (113769) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [52, 38, 28, 305, 287, 291, 276], ⟨areaIndex (0, 2, 9), true, ((mkRat (126239) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [52, 38, 28, 305, 290, 293, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (197573) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (176212869163) 226750000000))⟩, ⟨.seed (.cost (1, 2, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (384143717) 781250000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1156) 625)⟩, [295, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (28583) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [285, 307, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (180821) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [45, 301, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (714681) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [286, 10, 308], ⟨areaIndex (0, 4, 6), true, ((mkRat (318893) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [299, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (324241) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 305, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (58849) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 294, 313, 9, 45], ⟨areaIndex (0, 2, 7), true, ((mkRat (85869) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [313, 15, 310, 10, 94], ⟨areaIndex (0, 2, 5), true, ((mkRat (31001) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 311, 315, 15, 94], ⟨areaIndex (0, 5, 6), true, ((mkRat (52143) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 283, 8, 304], ⟨areaIndex (1, 3, 6), true, ((mkRat (5243) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [254, 1, 317, 6, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (30417) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [38, 1, 317, 316, 48], ⟨areaIndex (1, 4, 9), true, ((mkRat (108787) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 321, 10, 314], ⟨areaIndex (1, 3, 5), true, ((mkRat (35761) 250000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [317, 15, 38, 2, 28, 10, 55], ⟨areaIndex (0, 5, 7), true, ((mkRat (117423) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [322, 319, 6, 20, 1, 29, 288], ⟨areaIndex (2, 4, 5), true, ((mkRat (9083) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [322, 320, 6, 27, 1, 34, 288], ⟨areaIndex (4, 5, 6), true, ((mkRat (121989) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [20, 319, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (77501) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [322, 45, 42], ⟨areaIndex (0, 1, 3), false, ((mkRat (997131) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [317, 48, 42], ⟨areaIndex (0, 1, 7), false, ((mkRat (15194) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [27, 2, 320], ⟨areaIndex (0, 1, 6), true, ((mkRat (145143) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [326, 319, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (90583) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [327, 10, 320], ⟨areaIndex (0, 4, 6), true, ((mkRat (12771) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 316, 201], ⟨areaIndex (0, 4, 7), true, ((mkRat (746823) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [30, 21, 321], ⟨areaIndex (1, 2, 3), true, ((mkRat (12683) 40000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [38, 323, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (294787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [40, 20, 319, 2, 6, 322, 312], ⟨areaIndex (3, 4, 5), true, ((mkRat (59969) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [300, 27, 320, 2, 334, 336, 302], ⟨areaIndex (4, 5, 7), true, ((mkRat (73469) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [300, 27, 320, 2, 316, 323, 303], ⟨areaIndex (4, 5, 9), true, ((mkRat (69623) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [304, 34, 320, 8, 329, 306], ⟨areaIndex (0, 1, 6), false, ((mkRat (738999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [304, 34, 320, 8, 6, 337], ⟨areaIndex (3, 4, 6), true, ((mkRat (36811) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [304, 34, 320, 8, 334, 254, 338], ⟨areaIndex (4, 6, 7), true, ((mkRat (84261) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [304, 34, 320, 8, 316, 33, 339], ⟨areaIndex (4, 6, 9), true, ((mkRat (27293) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [48, 338, 325, 10, 45, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (592507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [48, 38, 201, 316, 1, 336], ⟨areaIndex (1, 4, 9), true, ((mkRat (108971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, false⟩, [94, 339, 15, 10, 42, 309], ⟨areaIndex (0, 1, 5), false, ((mkRat (344631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [94, 339, 15, 10, 332, 310], ⟨areaIndex (0, 2, 5), true, ((mkRat (7759) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 6, false⟩, [94, 339, 15, 10, 333, 311], ⟨areaIndex (0, 5, 6), true, ((mkRat (104363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 1, false⟩, [52, 38, 28, 345, 42, 330], ⟨areaIndex (0, 1, 9), false, ((mkRat (17759) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [52, 38, 28, 345, 328, 332, 318], ⟨areaIndex (0, 2, 9), true, ((mkRat (253039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [52, 38, 28, 345, 331, 333, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (197713) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (176212869163) 226750000000))⟩, ⟨.seed (.cost (1, 2, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (384143717) 781250000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1156) 625)⟩, [335, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (57241) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [326, 347, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (45309) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [45, 341, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (357043) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [327, 10, 348], ⟨areaIndex (0, 4, 6), true, ((mkRat (39919) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [339, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (162623) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 345, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (294971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 334, 353, 9, 45], ⟨areaIndex (0, 2, 7), true, ((mkRat (172109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [353, 15, 350, 10, 94], ⟨areaIndex (0, 2, 5), true, ((mkRat (24857) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 351, 355, 15, 94], ⟨areaIndex (0, 5, 6), true, ((mkRat (104407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 324, 8, 344], ⟨areaIndex (1, 3, 6), true, ((mkRat (65691) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [254, 1, 357, 6, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (60967) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [38, 1, 357, 356, 48], ⟨areaIndex (1, 4, 9), true, ((mkRat (109343) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 361, 10, 354], ⟨areaIndex (1, 3, 5), true, ((mkRat (143203) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [357, 15, 38, 2, 28, 10, 55], ⟨areaIndex (0, 5, 7), true, ((mkRat (235201) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [362, 359, 6, 20, 1, 29, 329], ⟨areaIndex (2, 4, 5), true, ((mkRat (145643) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [362, 360, 6, 27, 1, 34, 329], ⟨areaIndex (4, 5, 6), true, ((mkRat (61109) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [20, 359, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (62057) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [362, 45, 42], ⟨areaIndex (0, 1, 3), false, ((mkRat (498233) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [27, 2, 360], ⟨areaIndex (0, 1, 6), true, ((mkRat (290407) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [366, 359, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (22683) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [367, 10, 360], ⟨areaIndex (0, 4, 6), true, ((mkRat (2557) 8000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 356, 201], ⟨areaIndex (0, 4, 7), true, ((mkRat (186957) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [30, 21, 361], ⟨areaIndex (1, 2, 3), true, ((mkRat (158691) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [38, 363, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (295343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [40, 20, 359, 2, 6, 362, 352], ⟨areaIndex (3, 4, 5), true, ((mkRat (60037) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [340, 27, 360, 2, 373, 375, 342], ⟨areaIndex (4, 5, 7), true, ((mkRat (184069) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [340, 27, 360, 2, 356, 363, 343], ⟨areaIndex (4, 5, 9), true, ((mkRat (69963) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [344, 34, 360, 8, 369, 346], ⟨areaIndex (0, 1, 6), false, ((mkRat (737749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [344, 34, 360, 8, 6, 376], ⟨areaIndex (3, 4, 6), true, ((mkRat (92243) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [344, 34, 360, 8, 373, 254, 377], ⟨areaIndex (4, 6, 7), true, ((mkRat (210857) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [344, 34, 360, 8, 356, 33, 378], ⟨areaIndex (4, 6, 9), true, ((mkRat (68409) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [48, 377, 365, 10, 45, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (118337) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [48, 38, 201, 356, 1, 375], ⟨areaIndex (1, 4, 9), true, ((mkRat (109469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, false⟩, [94, 378, 15, 10, 42, 349], ⟨areaIndex (0, 1, 5), false, ((mkRat (68703) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [94, 378, 15, 10, 371, 350], ⟨areaIndex (0, 2, 5), true, ((mkRat (124377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 6, false⟩, [94, 378, 15, 10, 372, 351], ⟨areaIndex (0, 5, 6), true, ((mkRat (52231) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [52, 38, 28, 384, 368, 371, 358], ⟨areaIndex (0, 2, 9), true, ((mkRat (63361) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [52, 38, 28, 384, 370, 372, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (19783) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (176212869163) 226750000000))⟩, ⟨.seed (.cost (1, 2, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (384143717) 781250000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1156) 625)⟩, [374, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (114593) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [366, 386, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (18151) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [45, 380, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (142731) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [367, 10, 387], ⟨areaIndex (0, 4, 6), true, ((mkRat (999) 3125))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [378, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (162963) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 384, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (295469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 373, 391, 9, 45], ⟨areaIndex (0, 2, 7), true, ((mkRat (172357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [391, 15, 388, 10, 94], ⟨areaIndex (0, 2, 5), true, ((mkRat (62239) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 389, 393, 15, 94], ⟨areaIndex (0, 5, 6), true, ((mkRat (104497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 364, 8, 383], ⟨areaIndex (1, 3, 6), true, ((mkRat (13159) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [254, 1, 395, 6, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (30529) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [38, 1, 395, 394, 48], ⟨areaIndex (1, 4, 9), true, ((mkRat (54861) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [37, 394, 38, 12, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (49583) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 399, 10, 392], ⟨areaIndex (1, 3, 5), true, ((mkRat (143317) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [395, 15, 38, 2, 28, 10, 55], ⟨areaIndex (0, 5, 7), true, ((mkRat (58861) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [282, 2, 12, 403, 292, 24, 45], ⟨areaIndex (1, 5, 8), true, ((mkRat (33983) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [400, 397, 6, 20, 1, 29, 369], ⟨areaIndex (2, 4, 5), true, ((mkRat (2279) 15625))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [400, 398, 6, 27, 1, 34, 369], ⟨areaIndex (4, 5, 6), true, ((mkRat (979) 8000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 39, 254, 18, 9, 402, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (931) 6250))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [20, 397, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (155239) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [400, 45, 42], ⟨areaIndex (0, 1, 3), false, ((mkRat (996011) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [395, 48, 42], ⟨areaIndex (0, 1, 7), false, ((mkRat (121399) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [27, 2, 398], ⟨areaIndex (0, 1, 6), true, ((mkRat (290497) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [406, 397, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (181667) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [407, 10, 398], ⟨areaIndex (0, 4, 6), true, ((mkRat (4998) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 394, 201], ⟨areaIndex (0, 4, 7), true, ((mkRat (187127) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [38, 401, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (147861) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [40, 20, 397, 2, 6, 400, 390], ⟨areaIndex (3, 4, 5), true, ((mkRat (30043) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [379, 27, 398, 2, 415, 416, 381], ⟨areaIndex (4, 5, 7), true, ((mkRat (184341) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [379, 27, 398, 2, 394, 401, 382], ⟨areaIndex (4, 5, 9), true, ((mkRat (17549) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [383, 34, 398, 8, 410, 385], ⟨areaIndex (0, 1, 6), false, ((mkRat (368451) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [383, 34, 398, 8, 415, 254, 418], ⟨areaIndex (4, 6, 7), true, ((mkRat (421993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [383, 34, 398, 8, 394, 33, 419], ⟨areaIndex (4, 6, 9), true, ((mkRat (137059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [48, 418, 404, 10, 45, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (591121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 4, 8, true⟩, [48, 418, 404, 10, 12, 37], ⟨areaIndex (4, 5, 8), true, ((mkRat (276543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [48, 38, 201, 394, 1, 416], ⟨areaIndex (1, 4, 9), true, ((mkRat (109809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [94, 419, 15, 10, 413, 388], ⟨areaIndex (0, 2, 5), true, ((mkRat (124541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 6, false⟩, [94, 419, 15, 10, 414, 389], ⟨areaIndex (0, 5, 6), true, ((mkRat (20907) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 1, false⟩, [52, 38, 28, 425, 42, 411], ⟨areaIndex (0, 1, 9), false, ((mkRat (56767) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [52, 38, 28, 425, 409, 413, 396], ⟨areaIndex (0, 2, 9), true, ((mkRat (253717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [52, 38, 28, 425, 412, 414, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (197913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [54, 402, 408, 33, 403, 24, 405], ⟨areaIndex (1, 5, 9), true, ((mkRat (55007) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [431, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (148007) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [406, 426, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (363397) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [407, 10, 427], ⟨areaIndex (0, 4, 6), true, ((mkRat (31991) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [419, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (40799) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 425, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (295809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [433, 15, 429, 10, 94], ⟨areaIndex (0, 2, 5), true, ((mkRat (124609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 430, 434, 15, 94], ⟨areaIndex (0, 5, 6), true, ((mkRat (1307) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [417, 8, 34, 6, 423], ⟨areaIndex (3, 4, 6), true, ((mkRat (184957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [254, 1, 436, 6, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (305601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [38, 1, 436, 435, 48], ⟨areaIndex (1, 4, 9), true, ((mkRat (54991) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [436, 15, 38, 2, 28, 10, 55], ⟨areaIndex (0, 5, 7), true, ((mkRat (23561) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [440, 437, 6, 20, 1, 29, 410], ⟨areaIndex (2, 4, 5), true, ((mkRat (73001) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 421, 440, 16, 1, 35, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (166441) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [20, 437, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (310609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [440, 45, 42], ⟨areaIndex (0, 1, 3), false, ((mkRat (9957) 10000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [27, 2, 438], ⟨areaIndex (0, 1, 6), true, ((mkRat (908) 3125))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [443, 437, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (363611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [439, 45, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (22287) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 8, 438], ⟨areaIndex (0, 3, 5), true, ((mkRat (908) 3125))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 435, 201], ⟨areaIndex (0, 4, 7), true, ((mkRat (374487) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [38, 441, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (147991) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [420, 27, 438, 2, 451, 452, 421], ⟨areaIndex (4, 5, 7), true, ((mkRat (184527) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [420, 27, 438, 2, 435, 441, 422], ⟨areaIndex (4, 5, 9), true, ((mkRat (140711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 8, true⟩, [423, 34, 438, 8, 12, 282, 424], ⟨areaIndex (4, 6, 8), true, ((mkRat (354477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, false⟩, [94, 454, 15, 10, 42, 428], ⟨areaIndex (0, 1, 5), false, ((mkRat (171121) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [94, 454, 15, 10, 94], ⟨areaIndex (0, 4, 5), false, ((mkRat (226861) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 448 (0, 2, 4) true, [((mkRat (-363611) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 446 (0, 1, 3) false, [((mkRat (9957) 10000), []), (-1, [0])]⟩,
    ⟨.endpoint 12 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 31 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 36 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 254 (3, 4, 7) false, [((mkRat (-339841) 250000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 440 (1, 3, 4) true, [((mkRat (694399) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 37 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 82 (1, 7, 8) true, [((mkRat (-151769) 1000000), []), (-1, [0, 8]), (1, [0, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 452 (1, 4, 7) false, [((mkRat (-147991) 500000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 456 (0, 1, 5) false, [((mkRat (171121) 500000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 20 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 455 (4, 6, 8) true, [((mkRat (-354477) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 447 (0, 1, 6) false, [((mkRat (-908) 3125), []), (1, [0, 6])]⟩,
    ⟨.endpoint 240 (3, 7, 9) true, [((mkRat (-43341) 250000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 33 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 432 (0, 1, 9) false, [((mkRat (-148007) 500000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 38 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 450 (0, 3, 5) true, [((mkRat (-908) 3125), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 8 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 10 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 457 (0, 4, 5) false, [((mkRat (226861) 1000000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 201 (0, 7, 9) true, [((mkRat (-164791) 500000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 28 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 449 (0, 4, 6) false, [((mkRat (22287) 31250), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 435 (0, 4, 9) false, [((mkRat (-40799) 125000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 94 (0, 4, 9) false, [((mkRat (115143) 250000), []), (1, [3, 13]), (-1, [12])]⟩,
    ⟨.endpoint 444 (1, 6, 7) true, [((mkRat (-166441) 500000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 453 (4, 5, 7) true, [((mkRat (-184527) 500000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 9, 4, 1) [5] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.relation (.quad (1, 7, 8, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 11]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .extremeSum, [((mkRat (-17029) 10000), []), (1, [8]), (1, [11])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 445 (0, 1, 2) false, [((mkRat (-310609) 1000000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 35 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 34 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 442 (0, 5, 7) false, [((mkRat (-23561) 100000), []), (-1, [4, 9]), (1, [5, 8])]⟩],
    [⟨0, 1, true, ((mkRat (363611) 1000000))⟩,
    ⟨1, 0, false, ((mkRat (9957) 10000))⟩,
    ⟨2, 3, false, ((mkRat (310083) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (375163) 500000))⟩,
    ⟨3, 3, true, ((mkRat (93401) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (195243) 200000))⟩,
    ⟨5, 8, true, ((mkRat (199327) 250000))⟩,
    ⟨5, 9, true, ((mkRat (467749) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (9833) 20000))⟩,
    ⟨7, 0, false, ((mkRat (963681) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (882041) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (78997) 125000))⟩,
    ⟨10, 0, false, ((mkRat (799467) 1000000))⟩,
    ⟨10, 9, false, ((mkRat (400629) 500000))⟩,
    ⟨11, 4, false, ((mkRat (98629) 200000))⟩,
    ⟨12, 1, true, ((mkRat (371177) 1000000))⟩,
    ⟨12, 5, false, ((mkRat (302961) 500000))⟩,
    ⟨13, 7, false, ((mkRat (137597) 250000))⟩,
    ⟨14, 6, true, ((mkRat (181721) 500000))⟩,
    ⟨15, 12, false, ((mkRat (18861) 25000))⟩,
    ⟨16, 13, true, ((mkRat (4429) 10000))⟩,
    ⟨17, 12, true, ((mkRat (46283) 125000))⟩,
    ⟨18, 13, false, ((mkRat (423933) 500000))⟩,
    ⟨19, 5, true, ((mkRat (37749) 125000))⟩,
    ⟨20, 7, true, ((mkRat (63811) 500000))⟩,
    ⟨21, 4, true, ((mkRat (60603) 500000))⟩,
    ⟨22, 4, false, ((mkRat (103687) 250000))⟩,
    ⟨23, 13, true, ((mkRat (255811) 500000))⟩,
    ⟨24, 13, true, ((mkRat (154793) 250000))⟩,
    ⟨25, 6, false, ((mkRat (17677) 20000))⟩,
    ⟨26, 12, true, ((mkRat (384223) 1000000))⟩,
    ⟨27, 12, false, ((mkRat (723481) 1000000))⟩,
    ⟨28, 7, false, ((mkRat (58521) 125000))⟩,
    ⟨29, 5, false, ((mkRat (120849) 200000))⟩,
    ⟨30, 1, false, ((mkRat (799467) 1000000))⟩,
    ⟨31, 2, false, ((mkRat (402157) 1000000))⟩,
    ⟨32, 12, true, ((mkRat (393093) 1000000))⟩,
    ⟨33, 11, true, ((mkRat (694809) 1000000))⟩,
    ⟨34, 8, true, ((mkRat (176411) 200000))⟩,
    ⟨34, 10, false, ((mkRat (868271) 1000000))⟩,
    ⟨35, 11, true, ((mkRat (7029) 10000))⟩,
    ⟨36, 11, true, ((mkRat (703353) 1000000))⟩,
    ⟨37, 2, true, ((mkRat (116327) 1000000))⟩,
    ⟨38, 1, true, ((mkRat (9713) 25000))⟩,
    ⟨2, 3, false, ((mkRat (61943) 250000))⟩,
    ⟨2, 10, true, ((mkRat (759693) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (116327) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (503331) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (43211) 50000))⟩,
    ⟨6, 2, false, ((mkRat (98647) 250000))⟩,
    ⟨6, 9, true, ((mkRat (522997) 1000000))⟩,
    ⟨10, 0, false, ((mkRat (190911) 250000))⟩,
    ⟨10, 9, false, ((mkRat (19503) 25000))⟩,
    ⟨39, 4, true, ((mkRat (15223) 125000))⟩,
    ⟨12, 1, true, ((mkRat (4029) 10000))⟩,
    ⟨12, 4, false, ((mkRat (90381) 250000))⟩,
    ⟨12, 5, false, ((mkRat (53099) 100000))⟩,
    ⟨40, 6, false, ((mkRat (859897) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (380491) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (83389) 100000))⟩,
    ⟨41, 7, false, ((mkRat (24057) 62500))⟩,
    ⟨19, 5, true, ((mkRat (152363) 500000))⟩,
    ⟨20, 7, true, ((mkRat (137261) 1000000))⟩,
    ⟨21, 4, true, ((mkRat (128447) 1000000))⟩,
    ⟨22, 4, false, ((mkRat (179213) 500000))⟩,
    ⟨24, 13, true, ((mkRat (26367) 40000))⟩,
    ⟨25, 6, false, ((mkRat (161711) 200000))⟩,
    ⟨26, 12, true, ((mkRat (403071) 1000000))⟩,
    ⟨27, 12, false, ((mkRat (667187) 1000000))⟩,
    ⟨30, 1, false, ((mkRat (190911) 250000))⟩,
    ⟨31, 2, false, ((mkRat (386647) 1000000))⟩,
    ⟨32, 12, true, ((mkRat (84623) 200000))⟩,
    ⟨33, 11, true, ((mkRat (183901) 250000))⟩,
    ⟨34, 8, true, ((mkRat (224949) 250000))⟩,
    ⟨34, 10, false, ((mkRat (859897) 1000000))⟩,
    ⟨37, 2, true, ((mkRat (15223) 125000))⟩,
    ⟨38, 1, true, ((mkRat (81349) 200000))⟩,
    ⟨2, 3, false, ((mkRat (9021) 40000))⟩,
    ⟨2, 10, true, ((mkRat (77957) 100000))⟩,
    ⟨3, 3, true, ((mkRat (15223) 125000))⟩,
    ⟨5, 2, false, ((mkRat (179109) 500000))⟩,
    ⟨5, 8, true, ((mkRat (915093) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (271843) 500000))⟩,
    ⟨5, 10, false, ((mkRat (171747) 200000))⟩,
    ⟨10, 0, false, ((mkRat (750707) 1000000))⟩,
    ⟨10, 9, false, ((mkRat (776261) 1000000))⟩,
    ⟨12, 1, true, ((mkRat (21237) 50000))⟩,
    ⟨12, 4, false, ((mkRat (41223) 125000))⟩,
    ⟨12, 5, false, ((mkRat (125663) 250000))⟩,
    ⟨14, 6, true, ((mkRat (48381) 125000))⟩,
    ⟨18, 13, false, ((mkRat (822837) 1000000))⟩,
    ⟨41, 7, false, ((mkRat (353091) 1000000))⟩,
    ⟨19, 5, true, ((mkRat (153101) 500000))⟩,
    ⟨20, 7, true, ((mkRat (17517) 125000))⟩,
    ⟨21, 4, true, ((mkRat (13029) 100000))⟩,
    ⟨42, 5, true, ((mkRat (153223) 500000))⟩,
    ⟨24, 13, true, ((mkRat (171509) 250000))⟩,
    ⟨25, 6, false, ((mkRat (158563) 200000))⟩,
    ⟨27, 12, false, ((mkRat (646143) 1000000))⟩,
    ⟨30, 1, false, ((mkRat (750707) 1000000))⟩,
    ⟨32, 12, true, ((mkRat (86883) 200000))⟩,
    ⟨33, 11, true, ((mkRat (759071) 1000000))⟩,
    ⟨34, 2, false, ((mkRat (354359) 1000000))⟩,
    ⟨34, 8, true, ((mkRat (230417) 250000))⟩,
    ⟨34, 10, false, ((mkRat (428951) 500000))⟩],
    [((mkRat (347) 500), (mkRat (750707) 1000000)), ((mkRat (21237) 50000), (mkRat (750707) 1000000)), ((mkRat (15223) 125000), (mkRat (354359) 1000000)), ((mkRat (15223) 125000), (mkRat (9021) 40000)), ((mkRat (13029) 100000), (mkRat (41223) 125000)), ((mkRat (153223) 500000), (mkRat (125663) 250000)), ((mkRat (48381) 125000), (mkRat (158563) 200000)), ((mkRat (17517) 125000), (mkRat (353091) 1000000)), ((mkRat (230417) 250000), 1), ((mkRat (271843) 500000), (mkRat (776261) 1000000)), ((mkRat (77957) 100000), (mkRat (428951) 500000)), ((mkRat (759071) 1000000), 1), ((mkRat (86883) 200000), (mkRat (646143) 1000000)), ((mkRat (171509) 250000), (mkRat (822837) 1000000))]⟩⟩

def bittt_node_rmpppmmmmpppppEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-457069412663) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-12296686089) 40000000000)),
    .box (0, 4, 9) false ((mkRat (-9953787423) 40000000000)),
    .box (0, 6, 8) true ((mkRat (4560281337) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-17348088063) 62500000000)),
    .box (1, 3, 5) false ((mkRat (-41254979) 15625000000)),
    .box (1, 3, 9) true ((mkRat (-5375425821) 50000000000)),
    .box (1, 5, 7) true ((mkRat (-3962130509) 31250000000)),
    .box (1, 5, 8) true ((mkRat (-3152945219) 20000000000)),
    .box (1, 5, 9) true ((mkRat (-20124510411) 250000000000)),
    .box (1, 6, 7) true ((mkRat (-97516861151) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-145474014769) 500000000000)),
    .box (1, 6, 9) true ((mkRat (-4858328631) 40000000000)),
    .box (1, 8, 9) false ((mkRat (82261701509) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (3582839957) 62500000000)),
    .box (2, 4, 9) false ((mkRat (-5500219819) 125000000000)),
    .box (2, 5, 7) false ((mkRat (-25488480713) 125000000000)),
    .box (2, 5, 8) false ((mkRat (-22601822507) 125000000000)),
    .box (2, 5, 9) false ((mkRat (-34054049733) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-6761759329) 40000000000)),
    .box (2, 8, 9) true ((mkRat (-550578847) 25000000000)),
    .box (3, 4, 5) true ((mkRat (-7940938849) 31250000000)),
    .box (3, 5, 8) false ((mkRat (-119278115901) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-138422935827) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-16209861017) 200000000000)),
    .box (3, 6, 9) false ((mkRat (556768759) 40000000000)),
    .box (4, 5, 6) true ((mkRat (733174877) 15625000000)),
    .box (4, 5, 7) true ((mkRat (-149325243719) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-17789362761) 250000000000)),
    .box (4, 6, 7) true ((mkRat (-191478802927) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (859516331) 20000000000)),
    .box (5, 6, 7) true ((mkRat (441922849) 25000000000)),
    .box (5, 6, 8) true ((mkRat (-128505389) 100000000000)),
    .box (5, 6, 9) true ((mkRat (-1396055241) 200000000000)),
    .box (5, 7, 9) true ((mkRat (-159361587) 40000000000)),
    .box (6, 7, 9) true ((mkRat (-273431299) 4000000000)),
    .box (6, 8, 9) true ((mkRat (7384530013) 200000000000)),
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩],
   .capacity (0, 1, 8) false [5, 9] ((mkRat (322016518357) 500000000000))⟩

def bittt_node_rmpppmmmmpppppStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (310337) 1000000), (mkRat (976229) 1000000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (3877) 12500)), ((mkRat (15001) 125000), (mkRat (599717) 1000000)), ((mkRat (4538) 15625), (mkRat (390903) 500000)), ((mkRat (150231) 500000), (mkRat (907) 1000)), ((mkRat (121623) 1000000), (mkRat (589537) 1000000)), ((mkRat (797251) 1000000), 1), ((mkRat (467733) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (440903) 500000)), ((mkRat (121133) 200000), 1), ((mkRat (345839) 1000000), (mkRat (799961) 1000000)), ((mkRat (49653) 125000), (mkRat (864609) 1000000))]

def bittt_node_rmpppmmmmpppppStage0Facts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmpppmmmmpppppStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmpppppStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppppStage0Facts1 : List SFact := bittt_node_rmpppmmmmpppppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppppStage0Facts0
theorem bittt_node_rmpppmmmmpppppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts0 bittt_node_rmpppmmmmpppppStage0SignData1 = some bittt_node_rmpppmmmmpppppStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmpppppStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppppStage0Facts2 : List SFact := bittt_node_rmpppmmmmpppppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppppStage0Facts1
theorem bittt_node_rmpppmmmmpppppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts1 bittt_node_rmpppmmmmpppppStage0SignData2 = some bittt_node_rmpppmmmmpppppStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmpppppStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppppStage0Facts3 : List SFact := bittt_node_rmpppmmmmpppppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppppStage0Facts2
theorem bittt_node_rmpppmmmmpppppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts2 bittt_node_rmpppmmmmpppppStage0SignData3 = some bittt_node_rmpppmmmmpppppStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmpppppStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppppStage0Facts4 : List SFact := bittt_node_rmpppmmmmpppppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppppStage0Facts3
theorem bittt_node_rmpppmmmmpppppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts3 bittt_node_rmpppmmmmpppppStage0SignData4 = some bittt_node_rmpppmmmmpppppStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmpppppStage0.signs.drop 32).take 7
def bittt_node_rmpppmmmmpppppStage0Facts5 : List SFact := bittt_node_rmpppmmmmpppppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppppStage0Facts4
theorem bittt_node_rmpppmmmmpppppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts4 bittt_node_rmpppmmmmpppppStage0SignData5 = some bittt_node_rmpppmmmmpppppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts0 bittt_node_rmpppmmmmpppppStage0.signs = some bittt_node_rmpppmmmmpppppStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmpppppStage0SignData1 ++ (bittt_node_rmpppmmmmpppppStage0SignData2 ++ (bittt_node_rmpppmmmmpppppStage0SignData3 ++ (bittt_node_rmpppmmmmpppppStage0SignData4 ++ (bittt_node_rmpppmmmmpppppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts0 steps = some bittt_node_rmpppmmmmpppppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppppStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppppStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppppStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppppStage0Signs4_checked (bittt_node_rmpppmmmmpppppStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmpppppStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppppStage0.area.seeds (48,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Seeds_checked : bittt_node_rmpppmmmmpppppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppppStage0Seeds0_checked, bittt_node_rmpppmmmmpppppStage0Seeds1_checked, bittt_node_rmpppmmmmpppppStage0Seeds2_checked, bittt_node_rmpppmmmmpppppStage0Seeds3_checked, bittt_node_rmpppmmmmpppppStage0Seeds4_checked, bittt_node_rmpppmmmmpppppStage0Seeds5_checked, bittt_node_rmpppmmmmpppppStage0Seeds6_checked]

def bittt_node_rmpppmmmmpppppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (310337) 1000000))⟩,
    ⟨34, true, ((mkRat (2480602627) 2834375000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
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
    ⟨137, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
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
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (976229) 1000000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (3877) 12500))⟩,
    ⟨17, false, (1)⟩,
    ⟨24, false, ((mkRat (976229) 1000000))⟩,
    ⟨34, false, ((mkRat (30973139) 31250000))⟩,
    ⟨35, false, ((mkRat (6018543421) 7812500000))⟩,
    ⟨37, false, ((mkRat (25192365023) 31250000000))⟩,
    ⟨47, false, ((mkRat (956500831) 1000000000))⟩,
    ⟨48, false, ((mkRat (165095831) 200000000))⟩,
    ⟨124, false, ((mkRat (256988557) 500000000))⟩,
    ⟨134, false, ((mkRat (384143717) 781250000))⟩,
    ⟨147, false, ((mkRat (4702237159) 12500000000))⟩,
    ⟨148, false, ((mkRat (743076549) 2500000000))⟩,
    ⟨348, false, ((mkRat (11150956019) 15625000000))⟩,
    ⟨149, false, ((mkRat (190179) 1000000))⟩,
    ⟨25, true, ((mkRat (24021) 250000))⟩,
    ⟨27, true, ((mkRat (38119) 250000))⟩,
    ⟨38, true, ((mkRat (11501) 40000))⟩,
    ⟨134, true, ((mkRat (8091) 40000))⟩,
    ⟨345, true, ((mkRat (68913) 500000))⟩,
    ⟨137, true, ((mkRat (50459) 200000))⟩,
    ⟨136, true, ((mkRat (95007) 1000000))⟩,
    ⟨346, true, ((mkRat (122291) 1000000))⟩,
    ⟨134, true, ((mkRat (35301) 125000))⟩,
    ⟨348, true, ((mkRat (11501) 40000))⟩,
    ⟨489, true, ((mkRat (23651) 250000))⟩,
    ⟨379, true, ((mkRat (32837) 250000))⟩,
    ⟨135, true, ((mkRat (136531) 1000000))⟩,
    ⟨57, true, ((mkRat (227391) 1000000))⟩,
    ⟨158, true, ((mkRat (149557) 1000000))⟩,
    ⟨245, true, ((mkRat (67237) 500000))⟩,
    ⟨456, true, ((mkRat (23261) 200000))⟩,
    ⟨79, true, ((mkRat (64327) 200000))⟩,
    ⟨389, true, ((mkRat (27963) 200000))⟩,
    ⟨12, true, ((mkRat (70521) 250000))⟩,
    ⟨16, false, ((mkRat (811993) 1000000))⟩,
    ⟨17, false, ((mkRat (987661) 1000000))⟩,
    ⟨24, true, ((mkRat (161779) 500000))⟩,
    ⟨46, true, ((mkRat (60461) 200000))⟩,
    ⟨123, true, ((mkRat (281007) 1000000))⟩,
    ⟨347, true, ((mkRat (79337) 250000))⟩,
    ⟨178, true, ((mkRat (151769) 1000000))⟩,
    ⟨457, true, ((mkRat (169613) 500000))⟩,
    ⟨459, true, ((mkRat (59197) 500000))⟩,
    ⟨345, true, ((mkRat (11343) 50000))⟩,
    ⟨25, true, ((mkRat (19961) 200000))⟩,
    ⟨35, false, ((mkRat (671281) 1000000))⟩,
    ⟨136, true, ((mkRat (57531) 500000))⟩,
    ⟨469, true, ((mkRat (61143) 500000))⟩,
    ⟨35, false, ((mkRat (155411) 250000))⟩,
    ⟨19, false, ((mkRat (143999) 250000))⟩,
    ⟨29, true, ((mkRat (226813) 1000000))⟩,
    ⟨39, true, ((mkRat (528987) 1000000))⟩,
    ⟨49, false, ((mkRat (115143) 250000))⟩,
    ⟨69, true, ((mkRat (23841) 125000))⟩,
    ⟨379, true, ((mkRat (35207) 250000))⟩,
    ⟨159, true, ((mkRat (5307) 50000))⟩,
    ⟨234, true, ((mkRat (202919) 1000000))⟩,
    ⟨15, false, ((mkRat (47107) 125000))⟩,
    ⟨24, true, ((mkRat (327279) 1000000))⟩,
    ⟨49, true, ((mkRat (152197) 500000))⟩,
    ⟨123, true, ((mkRat (150531) 500000))⟩,
    ⟨347, true, ((mkRat (81707) 250000))⟩,
    ⟨27, true, ((mkRat (31449) 200000))⟩,
    ⟨25, true, ((mkRat (111883) 1000000))⟩,
    ⟨56, true, ((mkRat (49777) 500000))⟩,
    ⟨136, true, ((mkRat (497) 4000))⟩,
    ⟨134, true, ((mkRat (143529) 500000))⟩,
    ⟨149, true, ((mkRat (9783) 100000))⟩,
    ⟨379, true, ((mkRat (171759) 1000000))⟩,
    ⟨135, true, ((mkRat (138633) 1000000))⟩,
    ⟨245, true, ((mkRat (2179) 15625))⟩,
    ⟨456, true, ((mkRat (59309) 500000))⟩,
    ⟨79, true, ((mkRat (329279) 1000000))⟩,
    ⟨12, true, ((mkRat (297883) 1000000))⟩,
    ⟨16, false, ((mkRat (3131) 4000))⟩,
    ⟨16, true, ((mkRat (142777) 500000))⟩,
    ⟨24, true, ((mkRat (344339) 1000000))⟩,
    ⟨35, true, ((mkRat (142777) 500000))⟩,
    ⟨46, true, ((mkRat (77793) 250000))⟩,
    ⟨47, true, ((mkRat (726673) 1000000))⟩,
    ⟨123, true, ((mkRat (1241) 4000))⟩,
    ⟨147, true, ((mkRat (28383) 100000))⟩,
    ⟨347, true, ((mkRat (357759) 1000000))⟩,
    ⟨345, true, ((mkRat (55321) 200000))⟩,
    ⟨457, true, ((mkRat (176049) 500000))⟩,
    ⟨459, true, ((mkRat (125277) 1000000))⟩,
    ⟨35, false, ((mkRat (19423) 31250))⟩,
    ⟨16, false, ((mkRat (757131) 1000000))⟩,
    ⟨346, true, ((mkRat (172341) 1000000))⟩,
    ⟨467, true, ((mkRat (102263) 250000))⟩,
    ⟨469, true, ((mkRat (6473) 50000))⟩,
    ⟨35, false, ((mkRat (304153) 500000))⟩,
    ⟨149, true, ((mkRat (99367) 1000000))⟩,
    ⟨15, false, ((mkRat (73129) 200000))⟩,
    ⟨25, true, ((mkRat (1802) 15625))⟩,
    ⟨56, true, ((mkRat (20269) 200000))⟩,
    ⟨29, true, ((mkRat (238267) 1000000))⟩,
    ⟨69, true, ((mkRat (9727) 50000))⟩,
    ⟨234, true, ((mkRat (56009) 250000))⟩,
    ⟨24, true, ((mkRat (43473) 125000))⟩,
    ⟨46, false, ((mkRat (3629) 5000))⟩,
    ⟨46, true, ((mkRat (312963) 1000000))⟩,
    ⟨49, true, ((mkRat (311277) 1000000))⟩,
    ⟨147, true, ((mkRat (285367) 1000000))⟩,
    ⟨27, true, ((mkRat (166083) 1000000))⟩,
    ⟨25, true, ((mkRat (118337) 1000000))⟩,
    ⟨56, true, ((mkRat (25619) 250000))⟩,
    ⟨136, true, ((mkRat (25459) 200000))⟩,
    ⟨134, true, ((mkRat (295891) 1000000))⟩,
    ⟨149, true, ((mkRat (10191) 100000))⟩,
    ⟨379, true, ((mkRat (173303) 1000000))⟩,
    ⟨135, true, ((mkRat (8773) 62500))⟩,
    ⟨57, true, ((mkRat (28813) 125000))⟩,
    ⟨245, true, ((mkRat (71177) 500000))⟩,
    ⟨456, true, ((mkRat (60181) 500000))⟩,
    ⟨79, true, ((mkRat (329571) 1000000))⟩,
    ⟨12, true, ((mkRat (304337) 1000000))⟩,
    ⟨17, false, ((mkRat (490647) 500000))⟩,
    ⟨16, true, ((mkRat (72119) 250000))⟩,
    ⟨24, true, ((mkRat (353691) 1000000))⟩,
    ⟨35, true, ((mkRat (72119) 250000))⟩,
    ⟨46, true, ((mkRat (157919) 500000))⟩,
    ⟨47, true, ((mkRat (91731) 125000))⟩,
    ⟨123, true, ((mkRat (62659) 200000))⟩,
    ⟨147, true, ((mkRat (28791) 100000))⟩,
    ⟨347, true, ((mkRat (359303) 1000000))⟩,
    ⟨345, true, ((mkRat (294777) 1000000))⟩,
    ⟨457, true, ((mkRat (71513) 200000))⟩,
    ⟨459, true, ((mkRat (131011) 1000000))⟩,
    ⟨35, false, ((mkRat (150841) 250000))⟩,
    ⟨16, false, ((mkRat (93511) 125000))⟩,
    ⟨346, true, ((mkRat (180333) 1000000))⟩,
    ⟨467, true, ((mkRat (207929) 500000))⟩,
    ⟨469, true, ((mkRat (132503) 1000000))⟩,
    ⟨35, false, ((mkRat (602641) 1000000))⟩,
    ⟨149, true, ((mkRat (102737) 1000000))⟩,
    ⟨15, false, ((mkRat (179237) 500000))⟩,
    ⟨25, true, ((mkRat (119529) 1000000))⟩,
    ⟨56, true, ((mkRat (6441) 62500))⟩,
    ⟨19, false, ((mkRat (572777) 1000000))⟩,
    ⟨29, true, ((mkRat (246643) 1000000))⟩,
    ⟨69, true, ((mkRat (3069) 15625))⟩,
    ⟨234, true, ((mkRat (113117) 500000))⟩,
    ⟨24, true, ((mkRat (354883) 1000000))⟩,
    ⟨46, false, ((mkRat (44863) 62500))⟩,
    ⟨46, true, ((mkRat (158209) 500000))⟩,
    ⟨49, true, ((mkRat (317011) 1000000))⟩,
    ⟨147, true, ((mkRat (288737) 1000000))⟩,
    ⟨27, true, ((mkRat (33751) 200000))⟩,
    ⟨25, true, ((mkRat (121461) 1000000))⟩,
    ⟨56, true, ((mkRat (1618) 15625))⟩,
    ⟨136, true, ((mkRat (3219) 25000))⟩,
    ⟨134, true, ((mkRat (2393) 8000))⟩,
    ⟨149, true, ((mkRat (104737) 1000000))⟩,
    ⟨379, true, ((mkRat (86681) 500000))⟩,
    ⟨135, true, ((mkRat (142121) 1000000))⟩,
    ⟨57, true, ((mkRat (29019) 125000))⟩,
    ⟨245, true, ((mkRat (143671) 1000000))⟩,
    ⟨456, true, ((mkRat (15127) 125000))⟩,
    ⟨79, true, ((mkRat (164791) 500000))⟩,
    ⟨12, true, ((mkRat (307461) 1000000))⟩,
    ⟨17, false, ((mkRat (244481) 250000))⟩,
    ⟨16, true, ((mkRat (18097) 62500))⟩,
    ⟨24, true, ((mkRat (89533) 250000))⟩,
    ⟨35, true, ((mkRat (18097) 62500))⟩,
    ⟨46, true, ((mkRat (4962) 15625))⟩,
    ⟨47, true, ((mkRat (739593) 1000000))⟩,
    ⟨123, true, ((mkRat (7869) 25000))⟩,
    ⟨147, true, ((mkRat (290737) 1000000))⟩,
    ⟨347, true, ((mkRat (179681) 500000))⟩,
    ⟨345, true, ((mkRat (2377) 8000))⟩,
    ⟨457, true, ((mkRat (90523) 250000))⟩,
    ⟨459, true, ((mkRat (67289) 500000))⟩,
    ⟨35, false, ((mkRat (75127) 125000))⟩,
    ⟨16, false, ((mkRat (372997) 500000))⟩,
    ⟨346, true, ((mkRat (907) 5000))⟩,
    ⟨467, true, ((mkRat (20931) 50000))⟩,
    ⟨469, true, ((mkRat (8381) 62500))⟩,
    ⟨35, false, ((mkRat (11959) 20000))⟩,
    ⟨149, true, ((mkRat (527) 5000))⟩,
    ⟨15, false, ((mkRat (70477) 200000))⟩,
    ⟨25, true, ((mkRat (122117) 1000000))⟩,
    ⟨56, true, ((mkRat (20757) 200000))⟩,
    ⟨19, false, ((mkRat (571073) 1000000))⟩,
    ⟨29, true, ((mkRat (31233) 125000))⟩,
    ⟨69, true, ((mkRat (19711) 100000))⟩,
    ⟨234, true, ((mkRat (56823) 250000))⟩,
    ⟨24, true, ((mkRat (89697) 250000))⟩,
    ⟨46, false, ((mkRat (716741) 1000000))⟩,
    ⟨46, true, ((mkRat (317801) 1000000))⟩,
    ⟨49, true, ((mkRat (160289) 500000))⟩,
    ⟨147, true, ((mkRat (1457) 5000))⟩,
    ⟨27, true, ((mkRat (170393) 1000000))⟩,
    ⟨25, true, ((mkRat (1229) 10000))⟩,
    ⟨56, true, ((mkRat (25993) 250000))⟩,
    ⟨136, true, ((mkRat (130043) 1000000))⟩,
    ⟨134, true, ((mkRat (301567) 1000000))⟩,
    ⟨149, true, ((mkRat (106707) 1000000))⟩,
    ⟨379, true, ((mkRat (43341) 250000))⟩,
    ⟨135, true, ((mkRat (142499) 1000000))⟩,
    ⟨57, true, ((mkRat (116727) 500000))⟩,
    ⟨245, true, ((mkRat (144401) 1000000))⟩,
    ⟨456, true, ((mkRat (24279) 200000))⟩,
    ⟨12, true, ((mkRat (3089) 10000))⟩,
    ⟨13, false, ((mkRat (499867) 500000))⟩,
    ⟨17, false, ((mkRat (975261) 1000000))⟩,
    ⟨16, true, ((mkRat (72493) 250000))⟩,
    ⟨24, true, ((mkRat (360301) 1000000))⟩,
    ⟨46, true, ((mkRat (318367) 1000000))⟩,
    ⟨47, true, ((mkRat (18579) 25000))⟩,
    ⟨123, true, ((mkRat (316043) 1000000))⟩,
    ⟨147, true, ((mkRat (292707) 1000000))⟩,
    ⟨347, true, ((mkRat (89841) 250000))⟩,
    ⟨345, true, ((mkRat (298363) 1000000))⟩,
    ⟨457, true, ((mkRat (4557) 12500))⟩,
    ⟨459, true, ((mkRat (136783) 1000000))⟩,
    ⟨16, false, ((mkRat (743561) 1000000))⟩,
    ⟨346, true, ((mkRat (182523) 1000000))⟩,
    ⟨467, true, ((mkRat (52483) 125000))⟩,
    ⟨469, true, ((mkRat (27041) 200000))⟩,
    ⟨35, false, ((mkRat (9303) 15625))⟩,
    ⟨149, true, ((mkRat (21429) 200000))⟩,
    ⟨15, false, ((mkRat (348789) 1000000))⟩,
    ⟨25, true, ((mkRat (61603) 500000))⟩,
    ⟨56, true, ((mkRat (52043) 500000))⟩,
    ⟨19, false, ((mkRat (569727) 1000000))⟩,
    ⟨29, true, ((mkRat (3931) 15625))⟩,
    ⟨69, true, ((mkRat (197411) 1000000))⟩,
    ⟨234, true, ((mkRat (228219) 1000000))⟩,
    ⟨24, true, ((mkRat (360607) 1000000))⟩,
    ⟨46, false, ((mkRat (357809) 500000))⟩,
    ⟨46, true, ((mkRat (318481) 1000000))⟩,
    ⟨49, true, ((mkRat (322783) 1000000))⟩,
    ⟨147, true, ((mkRat (58629) 200000))⟩,
    ⟨27, true, ((mkRat (4281) 25000))⟩,
    ⟨25, true, ((mkRat (24723) 200000))⟩,
    ⟨56, true, ((mkRat (10417) 100000))⟩,
    ⟨136, true, ((mkRat (6533) 50000))⟩,
    ⟨134, true, ((mkRat (75791) 250000))⟩,
    ⟨149, true, ((mkRat (107967) 1000000))⟩,
    ⟨348, true, ((mkRat (172917) 500000))⟩,
    ⟨135, true, ((mkRat (142803) 1000000))⟩,
    ⟨57, true, ((mkRat (58577) 250000))⟩,
    ⟨245, true, ((mkRat (144853) 1000000))⟩,
    ⟨456, true, ((mkRat (60827) 500000))⟩,
    ⟨12, true, ((mkRat (61923) 200000))⟩,
    ⟨13, false, ((mkRat (998137) 1000000))⟩,
    ⟨17, false, ((mkRat (243379) 250000))⟩,
    ⟨16, true, ((mkRat (29017) 100000))⟩,
    ⟨24, true, ((mkRat (90367) 250000))⟩,
    ⟨38, true, ((mkRat (395539) 1000000))⟩,
    ⟨46, true, ((mkRat (39853) 125000))⟩,
    ⟨47, true, ((mkRat (149073) 200000))⟩,
    ⟨123, true, ((mkRat (15833) 50000))⟩,
    ⟨147, true, ((mkRat (293967) 1000000))⟩,
    ⟨345, true, ((mkRat (299341) 1000000))⟩,
    ⟨457, true, ((mkRat (366171) 1000000))⟩,
    ⟨459, true, ((mkRat (138241) 1000000))⟩,
    ⟨16, false, ((mkRat (740801) 1000000))⟩,
    ⟨346, true, ((mkRat (9173) 50000))⟩,
    ⟨467, true, ((mkRat (5259) 12500))⟩,
    ⟨469, true, ((mkRat (67979) 500000))⟩,
    ⟨35, false, ((mkRat (593723) 1000000))⟩,
    ⟨149, true, ((mkRat (21649) 200000))⟩,
    ⟨15, false, ((mkRat (346311) 1000000))⟩,
    ⟨25, true, ((mkRat (123789) 1000000))⟩,
    ⟨56, true, ((mkRat (104239) 1000000))⟩,
    ⟨19, false, ((mkRat (113769) 200000))⟩,
    ⟨29, true, ((mkRat (126239) 500000))⟩,
    ⟨69, true, ((mkRat (197573) 1000000))⟩,
    ⟨234, true, ((mkRat (28583) 125000))⟩,
    ⟨24, true, ((mkRat (180821) 500000))⟩,
    ⟨46, false, ((mkRat (714681) 1000000))⟩,
    ⟨46, true, ((mkRat (318893) 1000000))⟩,
    ⟨49, true, ((mkRat (324241) 1000000))⟩,
    ⟨147, true, ((mkRat (58849) 200000))⟩,
    ⟨27, true, ((mkRat (85869) 500000))⟩,
    ⟨25, true, ((mkRat (31001) 250000))⟩,
    ⟨56, true, ((mkRat (52143) 500000))⟩,
    ⟨136, true, ((mkRat (5243) 40000))⟩,
    ⟨134, true, ((mkRat (30417) 100000))⟩,
    ⟨149, true, ((mkRat (108787) 1000000))⟩,
    ⟨135, true, ((mkRat (35761) 250000))⟩,
    ⟨57, true, ((mkRat (117423) 500000))⟩,
    ⟨245, true, ((mkRat (9083) 62500))⟩,
    ⟨456, true, ((mkRat (121989) 1000000))⟩,
    ⟨12, true, ((mkRat (77501) 250000))⟩,
    ⟨13, false, ((mkRat (997131) 1000000))⟩,
    ⟨17, false, ((mkRat (15194) 15625))⟩,
    ⟨16, true, ((mkRat (145143) 500000))⟩,
    ⟨24, true, ((mkRat (90583) 250000))⟩,
    ⟨46, true, ((mkRat (12771) 40000))⟩,
    ⟨47, true, ((mkRat (746823) 1000000))⟩,
    ⟨123, true, ((mkRat (12683) 40000))⟩,
    ⟨147, true, ((mkRat (294787) 1000000))⟩,
    ⟨345, true, ((mkRat (59969) 200000))⟩,
    ⟨457, true, ((mkRat (73469) 200000))⟩,
    ⟨459, true, ((mkRat (69623) 500000))⟩,
    ⟨16, false, ((mkRat (738999) 1000000))⟩,
    ⟨346, true, ((mkRat (36811) 200000))⟩,
    ⟨467, true, ((mkRat (84261) 200000))⟩,
    ⟨469, true, ((mkRat (27293) 200000))⟩,
    ⟨35, false, ((mkRat (592507) 1000000))⟩,
    ⟨149, true, ((mkRat (108971) 1000000))⟩,
    ⟨15, false, ((mkRat (344631) 1000000))⟩,
    ⟨25, true, ((mkRat (7759) 62500))⟩,
    ⟨56, true, ((mkRat (104363) 1000000))⟩,
    ⟨19, false, ((mkRat (17759) 31250))⟩,
    ⟨29, true, ((mkRat (253039) 1000000))⟩,
    ⟨69, true, ((mkRat (197713) 1000000))⟩,
    ⟨234, true, ((mkRat (57241) 250000))⟩,
    ⟨24, true, ((mkRat (45309) 125000))⟩,
    ⟨46, false, ((mkRat (357043) 500000))⟩,
    ⟨46, true, ((mkRat (39919) 125000))⟩,
    ⟨49, true, ((mkRat (162623) 500000))⟩,
    ⟨147, true, ((mkRat (294971) 1000000))⟩,
    ⟨27, true, ((mkRat (172109) 1000000))⟩,
    ⟨25, true, ((mkRat (24857) 200000))⟩,
    ⟨56, true, ((mkRat (104407) 1000000))⟩,
    ⟨136, true, ((mkRat (65691) 500000))⟩,
    ⟨134, true, ((mkRat (60967) 200000))⟩,
    ⟨149, true, ((mkRat (109343) 1000000))⟩,
    ⟨135, true, ((mkRat (143203) 1000000))⟩,
    ⟨57, true, ((mkRat (235201) 1000000))⟩,
    ⟨245, true, ((mkRat (145643) 1000000))⟩,
    ⟨456, true, ((mkRat (61109) 500000))⟩,
    ⟨12, true, ((mkRat (62057) 200000))⟩,
    ⟨13, false, ((mkRat (498233) 500000))⟩,
    ⟨16, true, ((mkRat (290407) 1000000))⟩,
    ⟨24, true, ((mkRat (22683) 62500))⟩,
    ⟨46, true, ((mkRat (2557) 8000))⟩,
    ⟨47, true, ((mkRat (186957) 250000))⟩,
    ⟨123, true, ((mkRat (158691) 500000))⟩,
    ⟨147, true, ((mkRat (295343) 1000000))⟩,
    ⟨345, true, ((mkRat (60037) 200000))⟩,
    ⟨457, true, ((mkRat (184069) 500000))⟩,
    ⟨459, true, ((mkRat (69963) 500000))⟩,
    ⟨16, false, ((mkRat (737749) 1000000))⟩,
    ⟨346, true, ((mkRat (92243) 500000))⟩,
    ⟨467, true, ((mkRat (210857) 500000))⟩,
    ⟨469, true, ((mkRat (68409) 500000))⟩,
    ⟨35, false, ((mkRat (118337) 200000))⟩,
    ⟨149, true, ((mkRat (109469) 1000000))⟩,
    ⟨15, false, ((mkRat (68703) 200000))⟩,
    ⟨25, true, ((mkRat (124377) 1000000))⟩,
    ⟨56, true, ((mkRat (52231) 500000))⟩,
    ⟨29, true, ((mkRat (63361) 250000))⟩,
    ⟨69, true, ((mkRat (19783) 100000))⟩,
    ⟨234, true, ((mkRat (114593) 500000))⟩,
    ⟨24, true, ((mkRat (18151) 50000))⟩,
    ⟨46, false, ((mkRat (142731) 200000))⟩,
    ⟨46, true, ((mkRat (999) 3125))⟩,
    ⟨49, true, ((mkRat (162963) 500000))⟩,
    ⟨147, true, ((mkRat (295469) 1000000))⟩,
    ⟨27, true, ((mkRat (172357) 1000000))⟩,
    ⟨25, true, ((mkRat (62239) 500000))⟩,
    ⟨56, true, ((mkRat (104497) 1000000))⟩,
    ⟨136, true, ((mkRat (13159) 100000))⟩,
    ⟨134, true, ((mkRat (30529) 100000))⟩,
    ⟨149, true, ((mkRat (54861) 500000))⟩,
    ⟨489, true, ((mkRat (49583) 500000))⟩,
    ⟨135, true, ((mkRat (143317) 1000000))⟩,
    ⟨57, true, ((mkRat (58861) 250000))⟩,
    ⟨158, true, ((mkRat (33983) 200000))⟩,
    ⟨245, true, ((mkRat (2279) 15625))⟩,
    ⟨456, true, ((mkRat (979) 8000))⟩,
    ⟨389, true, ((mkRat (931) 6250))⟩,
    ⟨12, true, ((mkRat (155239) 500000))⟩,
    ⟨13, false, ((mkRat (996011) 1000000))⟩,
    ⟨17, false, ((mkRat (121399) 125000))⟩,
    ⟨16, true, ((mkRat (290497) 1000000))⟩,
    ⟨24, true, ((mkRat (181667) 500000))⟩,
    ⟨46, true, ((mkRat (4998) 15625))⟩,
    ⟨47, true, ((mkRat (187127) 250000))⟩,
    ⟨147, true, ((mkRat (147861) 500000))⟩,
    ⟨345, true, ((mkRat (30043) 100000))⟩,
    ⟨457, true, ((mkRat (184341) 500000))⟩,
    ⟨459, true, ((mkRat (17549) 125000))⟩,
    ⟨16, false, ((mkRat (368451) 500000))⟩,
    ⟨467, true, ((mkRat (421993) 1000000))⟩,
    ⟨469, true, ((mkRat (137059) 1000000))⟩,
    ⟨35, false, ((mkRat (591121) 1000000))⟩,
    ⟨458, true, ((mkRat (276543) 1000000))⟩,
    ⟨149, true, ((mkRat (109809) 1000000))⟩,
    ⟨25, true, ((mkRat (124541) 1000000))⟩,
    ⟨56, true, ((mkRat (20907) 200000))⟩,
    ⟨19, false, ((mkRat (56767) 100000))⟩,
    ⟨29, true, ((mkRat (253717) 1000000))⟩,
    ⟨69, true, ((mkRat (197913) 1000000))⟩,
    ⟨159, true, ((mkRat (55007) 500000))⟩,
    ⟨19, true, ((mkRat (148007) 500000))⟩,
    ⟨24, true, ((mkRat (363397) 1000000))⟩,
    ⟨46, true, ((mkRat (31991) 100000))⟩,
    ⟨49, true, ((mkRat (40799) 125000))⟩,
    ⟨147, true, ((mkRat (295809) 1000000))⟩,
    ⟨25, true, ((mkRat (124609) 1000000))⟩,
    ⟨56, true, ((mkRat (1307) 12500))⟩,
    ⟨346, true, ((mkRat (184957) 1000000))⟩,
    ⟨134, true, ((mkRat (305601) 1000000))⟩,
    ⟨149, true, ((mkRat (54991) 500000))⟩,
    ⟨57, true, ((mkRat (23561) 100000))⟩,
    ⟨245, true, ((mkRat (73001) 500000))⟩,
    ⟨167, true, ((mkRat (166441) 500000))⟩,
    ⟨12, true, ((mkRat (310609) 1000000))⟩,
    ⟨13, false, ((mkRat (9957) 10000))⟩,
    ⟨16, true, ((mkRat (908) 3125))⟩,
    ⟨24, true, ((mkRat (363611) 1000000))⟩,
    ⟨46, false, ((mkRat (22287) 31250))⟩,
    ⟨35, true, ((mkRat (908) 3125))⟩,
    ⟨47, true, ((mkRat (374487) 500000))⟩,
    ⟨147, true, ((mkRat (147991) 500000))⟩,
    ⟨457, true, ((mkRat (184527) 500000))⟩,
    ⟨459, true, ((mkRat (140711) 1000000))⟩,
    ⟨468, true, ((mkRat (354477) 1000000))⟩,
    ⟨15, false, ((mkRat (171121) 500000))⟩,
    ⟨45, false, ((mkRat (226861) 1000000))⟩]
theorem bittt_node_rmpppmmmmpppppStage0Records_eq : bittt_node_rmpppmmmmpppppStage0Records = bittt_node_rmpppmmmmpppppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppppStage0Area0_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area1_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area2_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area3_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area4_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area5_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area6_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area7_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area8_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area9_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area10_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area11_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area12_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area13_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area14_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area15_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area16_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area17_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area18_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area19_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area20_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area21_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area22_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area23_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area24_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area25_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area26_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area27_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area28_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area29_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area30_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area31_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area32_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area33_checked :
    bittt_node_rmpppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records (396,7) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Area_checked :
    bittt_node_rmpppmmmmpppppStage0.area.check .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 7)] bittt_node_rmpppmmmmpppppStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppppStage0Area0_checked, bittt_node_rmpppmmmmpppppStage0Area1_checked, bittt_node_rmpppmmmmpppppStage0Area2_checked, bittt_node_rmpppmmmmpppppStage0Area3_checked, bittt_node_rmpppmmmmpppppStage0Area4_checked, bittt_node_rmpppmmmmpppppStage0Area5_checked, bittt_node_rmpppmmmmpppppStage0Area6_checked, bittt_node_rmpppmmmmpppppStage0Area7_checked, bittt_node_rmpppmmmmpppppStage0Area8_checked, bittt_node_rmpppmmmmpppppStage0Area9_checked, bittt_node_rmpppmmmmpppppStage0Area10_checked, bittt_node_rmpppmmmmpppppStage0Area11_checked, bittt_node_rmpppmmmmpppppStage0Area12_checked, bittt_node_rmpppmmmmpppppStage0Area13_checked, bittt_node_rmpppmmmmpppppStage0Area14_checked, bittt_node_rmpppmmmmpppppStage0Area15_checked, bittt_node_rmpppmmmmpppppStage0Area16_checked, bittt_node_rmpppmmmmpppppStage0Area17_checked, bittt_node_rmpppmmmmpppppStage0Area18_checked, bittt_node_rmpppmmmmpppppStage0Area19_checked, bittt_node_rmpppmmmmpppppStage0Area20_checked, bittt_node_rmpppmmmmpppppStage0Area21_checked, bittt_node_rmpppmmmmpppppStage0Area22_checked, bittt_node_rmpppmmmmpppppStage0Area23_checked, bittt_node_rmpppmmmmpppppStage0Area24_checked, bittt_node_rmpppmmmmpppppStage0Area25_checked, bittt_node_rmpppmmmmpppppStage0Area26_checked, bittt_node_rmpppmmmmpppppStage0Area27_checked, bittt_node_rmpppmmmmpppppStage0Area28_checked, bittt_node_rmpppmmmmpppppStage0Area29_checked, bittt_node_rmpppmmmmpppppStage0Area30_checked, bittt_node_rmpppmmmmpppppStage0Area31_checked, bittt_node_rmpppmmmmpppppStage0Area32_checked, bittt_node_rmpppmmmmpppppStage0Area33_checked]

theorem bittt_node_rmpppmmmmpppppStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmpppppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmpppppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmmmpppppStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Factors4_checked :
    (listSlice bittt_node_rmpppmmmmpppppStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Factors5_checked :
    (listSlice bittt_node_rmpppmmmmpppppStage0.coordinate.factors (40,3)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Factors_checked : bittt_node_rmpppmmmmpppppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppppStage0Factors0_checked, bittt_node_rmpppmmmmpppppStage0Factors1_checked, bittt_node_rmpppmmmmpppppStage0Factors2_checked, bittt_node_rmpppmmmmpppppStage0Factors3_checked, bittt_node_rmpppmmmmpppppStage0Factors4_checked, bittt_node_rmpppmmmmpppppStage0Factors5_checked]

def bittt_node_rmpppmmmmpppppStage0CutData1 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (9957) 10000)), ((mkRat (363611) 1000000), (mkRat (976229) 1000000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93401) 1000000), (mkRat (310083) 1000000)), ((mkRat (15001) 125000), (mkRat (599717) 1000000)), ((mkRat (4538) 15625), (mkRat (390903) 500000)), ((mkRat (150231) 500000), (mkRat (907) 1000)), ((mkRat (121623) 1000000), (mkRat (589537) 1000000)), ((mkRat (797251) 1000000), 1), ((mkRat (467733) 1000000), (mkRat (176421) 200000)), ((mkRat (375163) 500000), (mkRat (440903) 500000)), ((mkRat (121133) 200000), 1), ((mkRat (345839) 1000000), (mkRat (799961) 1000000)), ((mkRat (49653) 125000), (mkRat (864609) 1000000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0CutData1 = some bittt_node_rmpppmmmmpppppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData2 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (963681) 1000000)), ((mkRat (363611) 1000000), (mkRat (195243) 200000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93401) 1000000), (mkRat (310083) 1000000)), ((mkRat (15001) 125000), (mkRat (599717) 1000000)), ((mkRat (4538) 15625), (mkRat (390903) 500000)), ((mkRat (150231) 500000), (mkRat (907) 1000)), ((mkRat (121623) 1000000), (mkRat (589537) 1000000)), ((mkRat (199327) 250000), 1), ((mkRat (9833) 20000), (mkRat (176421) 200000)), ((mkRat (375163) 500000), (mkRat (440903) 500000)), ((mkRat (121133) 200000), 1), ((mkRat (345839) 1000000), (mkRat (799961) 1000000)), ((mkRat (49653) 125000), (mkRat (864609) 1000000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox1 bittt_node_rmpppmmmmpppppStage0CutData2 = some bittt_node_rmpppmmmmpppppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData3 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (799467) 1000000)), ((mkRat (363611) 1000000), (mkRat (195243) 200000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93401) 1000000), (mkRat (310083) 1000000)), ((mkRat (15001) 125000), (mkRat (98629) 200000)), ((mkRat (4538) 15625), (mkRat (390903) 500000)), ((mkRat (150231) 500000), (mkRat (907) 1000)), ((mkRat (121623) 1000000), (mkRat (589537) 1000000)), ((mkRat (199327) 250000), 1), ((mkRat (9833) 20000), (mkRat (400629) 500000)), ((mkRat (375163) 500000), (mkRat (440903) 500000)), ((mkRat (78997) 125000), 1), ((mkRat (345839) 1000000), (mkRat (799961) 1000000)), ((mkRat (49653) 125000), (mkRat (864609) 1000000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox2 bittt_node_rmpppmmmmpppppStage0CutData3 = some bittt_node_rmpppmmmmpppppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData4 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (799467) 1000000)), ((mkRat (371177) 1000000), (mkRat (195243) 200000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93401) 1000000), (mkRat (310083) 1000000)), ((mkRat (15001) 125000), (mkRat (98629) 200000)), ((mkRat (4538) 15625), (mkRat (302961) 500000)), ((mkRat (181721) 500000), (mkRat (907) 1000)), ((mkRat (121623) 1000000), (mkRat (137597) 250000)), ((mkRat (199327) 250000), 1), ((mkRat (9833) 20000), (mkRat (400629) 500000)), ((mkRat (375163) 500000), (mkRat (440903) 500000)), ((mkRat (78997) 125000), 1), ((mkRat (345839) 1000000), (mkRat (18861) 25000)), ((mkRat (49653) 125000), (mkRat (864609) 1000000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox3 bittt_node_rmpppmmmmpppppStage0CutData4 = some bittt_node_rmpppmmmmpppppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData5 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (799467) 1000000)), ((mkRat (371177) 1000000), (mkRat (195243) 200000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93401) 1000000), (mkRat (310083) 1000000)), ((mkRat (15001) 125000), (mkRat (98629) 200000)), ((mkRat (37749) 125000), (mkRat (302961) 500000)), ((mkRat (181721) 500000), (mkRat (907) 1000)), ((mkRat (63811) 500000), (mkRat (137597) 250000)), ((mkRat (199327) 250000), 1), ((mkRat (9833) 20000), (mkRat (400629) 500000)), ((mkRat (375163) 500000), (mkRat (440903) 500000)), ((mkRat (78997) 125000), 1), ((mkRat (46283) 125000), (mkRat (18861) 25000)), ((mkRat (4429) 10000), (mkRat (423933) 500000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox4 bittt_node_rmpppmmmmpppppStage0CutData5 = some bittt_node_rmpppmmmmpppppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData6 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (799467) 1000000)), ((mkRat (371177) 1000000), (mkRat (195243) 200000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93401) 1000000), (mkRat (310083) 1000000)), ((mkRat (60603) 500000), (mkRat (103687) 250000)), ((mkRat (37749) 125000), (mkRat (302961) 500000)), ((mkRat (181721) 500000), (mkRat (17677) 20000)), ((mkRat (63811) 500000), (mkRat (137597) 250000)), ((mkRat (199327) 250000), 1), ((mkRat (9833) 20000), (mkRat (400629) 500000)), ((mkRat (375163) 500000), (mkRat (440903) 500000)), ((mkRat (78997) 125000), 1), ((mkRat (46283) 125000), (mkRat (18861) 25000)), ((mkRat (154793) 250000), (mkRat (423933) 500000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox5 bittt_node_rmpppmmmmpppppStage0CutData6 = some bittt_node_rmpppmmmmpppppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData7 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (799467) 1000000)), ((mkRat (371177) 1000000), (mkRat (799467) 1000000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93401) 1000000), (mkRat (310083) 1000000)), ((mkRat (60603) 500000), (mkRat (103687) 250000)), ((mkRat (37749) 125000), (mkRat (120849) 200000)), ((mkRat (181721) 500000), (mkRat (17677) 20000)), ((mkRat (63811) 500000), (mkRat (58521) 125000)), ((mkRat (199327) 250000), 1), ((mkRat (9833) 20000), (mkRat (400629) 500000)), ((mkRat (375163) 500000), (mkRat (440903) 500000)), ((mkRat (78997) 125000), 1), ((mkRat (384223) 1000000), (mkRat (723481) 1000000)), ((mkRat (154793) 250000), (mkRat (423933) 500000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox6 bittt_node_rmpppmmmmpppppStage0CutData7 = some bittt_node_rmpppmmmmpppppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData8 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (799467) 1000000)), ((mkRat (371177) 1000000), (mkRat (799467) 1000000)), ((mkRat (2977) 31250), (mkRat (402157) 1000000)), ((mkRat (93401) 1000000), (mkRat (310083) 1000000)), ((mkRat (60603) 500000), (mkRat (103687) 250000)), ((mkRat (37749) 125000), (mkRat (120849) 200000)), ((mkRat (181721) 500000), (mkRat (17677) 20000)), ((mkRat (63811) 500000), (mkRat (58521) 125000)), ((mkRat (176411) 200000), 1), ((mkRat (9833) 20000), (mkRat (400629) 500000)), ((mkRat (375163) 500000), (mkRat (868271) 1000000)), ((mkRat (694809) 1000000), 1), ((mkRat (393093) 1000000), (mkRat (723481) 1000000)), ((mkRat (154793) 250000), (mkRat (423933) 500000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox7 bittt_node_rmpppmmmmpppppStage0CutData8 = some bittt_node_rmpppmmmmpppppStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData9 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (799467) 1000000)), ((mkRat (9713) 25000), (mkRat (799467) 1000000)), ((mkRat (116327) 1000000), (mkRat (402157) 1000000)), ((mkRat (93401) 1000000), (mkRat (61943) 250000)), ((mkRat (60603) 500000), (mkRat (103687) 250000)), ((mkRat (37749) 125000), (mkRat (120849) 200000)), ((mkRat (181721) 500000), (mkRat (17677) 20000)), ((mkRat (63811) 500000), (mkRat (58521) 125000)), ((mkRat (176411) 200000), 1), ((mkRat (9833) 20000), (mkRat (400629) 500000)), ((mkRat (375163) 500000), (mkRat (868271) 1000000)), ((mkRat (703353) 1000000), 1), ((mkRat (393093) 1000000), (mkRat (723481) 1000000)), ((mkRat (154793) 250000), (mkRat (423933) 500000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox8 bittt_node_rmpppmmmmpppppStage0CutData9 = some bittt_node_rmpppmmmmpppppStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData10 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (799467) 1000000)), ((mkRat (9713) 25000), (mkRat (799467) 1000000)), ((mkRat (116327) 1000000), (mkRat (98647) 250000)), ((mkRat (116327) 1000000), (mkRat (61943) 250000)), ((mkRat (60603) 500000), (mkRat (103687) 250000)), ((mkRat (37749) 125000), (mkRat (120849) 200000)), ((mkRat (181721) 500000), (mkRat (17677) 20000)), ((mkRat (63811) 500000), (mkRat (58521) 125000)), ((mkRat (176411) 200000), 1), ((mkRat (503331) 1000000), (mkRat (400629) 500000)), ((mkRat (759693) 1000000), (mkRat (43211) 50000)), ((mkRat (703353) 1000000), 1), ((mkRat (393093) 1000000), (mkRat (723481) 1000000)), ((mkRat (154793) 250000), (mkRat (423933) 500000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox9 bittt_node_rmpppmmmmpppppStage0CutData10 = some bittt_node_rmpppmmmmpppppStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData11 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (190911) 250000)), ((mkRat (4029) 10000), (mkRat (799467) 1000000)), ((mkRat (116327) 1000000), (mkRat (98647) 250000)), ((mkRat (116327) 1000000), (mkRat (61943) 250000)), ((mkRat (15223) 125000), (mkRat (103687) 250000)), ((mkRat (37749) 125000), (mkRat (120849) 200000)), ((mkRat (181721) 500000), (mkRat (17677) 20000)), ((mkRat (63811) 500000), (mkRat (58521) 125000)), ((mkRat (176411) 200000), 1), ((mkRat (522997) 1000000), (mkRat (19503) 25000)), ((mkRat (759693) 1000000), (mkRat (43211) 50000)), ((mkRat (703353) 1000000), 1), ((mkRat (393093) 1000000), (mkRat (723481) 1000000)), ((mkRat (154793) 250000), (mkRat (423933) 500000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox10 bittt_node_rmpppmmmmpppppStage0CutData11 = some bittt_node_rmpppmmmmpppppStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData12 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (190911) 250000)), ((mkRat (4029) 10000), (mkRat (799467) 1000000)), ((mkRat (116327) 1000000), (mkRat (98647) 250000)), ((mkRat (116327) 1000000), (mkRat (61943) 250000)), ((mkRat (15223) 125000), (mkRat (90381) 250000)), ((mkRat (37749) 125000), (mkRat (53099) 100000)), ((mkRat (380491) 1000000), (mkRat (859897) 1000000)), ((mkRat (63811) 500000), (mkRat (58521) 125000)), ((mkRat (176411) 200000), 1), ((mkRat (522997) 1000000), (mkRat (19503) 25000)), ((mkRat (759693) 1000000), (mkRat (43211) 50000)), ((mkRat (703353) 1000000), 1), ((mkRat (393093) 1000000), (mkRat (723481) 1000000)), ((mkRat (154793) 250000), (mkRat (83389) 100000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox11 bittt_node_rmpppmmmmpppppStage0CutData12 = some bittt_node_rmpppmmmmpppppStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData13 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (190911) 250000)), ((mkRat (4029) 10000), (mkRat (799467) 1000000)), ((mkRat (116327) 1000000), (mkRat (98647) 250000)), ((mkRat (116327) 1000000), (mkRat (61943) 250000)), ((mkRat (128447) 1000000), (mkRat (179213) 500000)), ((mkRat (152363) 500000), (mkRat (53099) 100000)), ((mkRat (380491) 1000000), (mkRat (859897) 1000000)), ((mkRat (137261) 1000000), (mkRat (24057) 62500)), ((mkRat (176411) 200000), 1), ((mkRat (522997) 1000000), (mkRat (19503) 25000)), ((mkRat (759693) 1000000), (mkRat (43211) 50000)), ((mkRat (703353) 1000000), 1), ((mkRat (393093) 1000000), (mkRat (723481) 1000000)), ((mkRat (154793) 250000), (mkRat (83389) 100000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox12 bittt_node_rmpppmmmmpppppStage0CutData13 = some bittt_node_rmpppmmmmpppppStage0CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData14 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (190911) 250000)), ((mkRat (4029) 10000), (mkRat (190911) 250000)), ((mkRat (116327) 1000000), (mkRat (98647) 250000)), ((mkRat (116327) 1000000), (mkRat (61943) 250000)), ((mkRat (128447) 1000000), (mkRat (179213) 500000)), ((mkRat (152363) 500000), (mkRat (53099) 100000)), ((mkRat (380491) 1000000), (mkRat (161711) 200000)), ((mkRat (137261) 1000000), (mkRat (24057) 62500)), ((mkRat (176411) 200000), 1), ((mkRat (522997) 1000000), (mkRat (19503) 25000)), ((mkRat (759693) 1000000), (mkRat (43211) 50000)), ((mkRat (703353) 1000000), 1), ((mkRat (403071) 1000000), (mkRat (667187) 1000000)), ((mkRat (26367) 40000), (mkRat (83389) 100000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox13 bittt_node_rmpppmmmmpppppStage0CutData14 = some bittt_node_rmpppmmmmpppppStage0CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData15 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (190911) 250000)), ((mkRat (4029) 10000), (mkRat (190911) 250000)), ((mkRat (116327) 1000000), (mkRat (386647) 1000000)), ((mkRat (116327) 1000000), (mkRat (61943) 250000)), ((mkRat (128447) 1000000), (mkRat (179213) 500000)), ((mkRat (152363) 500000), (mkRat (53099) 100000)), ((mkRat (380491) 1000000), (mkRat (161711) 200000)), ((mkRat (137261) 1000000), (mkRat (24057) 62500)), ((mkRat (224949) 250000), 1), ((mkRat (522997) 1000000), (mkRat (19503) 25000)), ((mkRat (759693) 1000000), (mkRat (859897) 1000000)), ((mkRat (183901) 250000), 1), ((mkRat (84623) 200000), (mkRat (667187) 1000000)), ((mkRat (26367) 40000), (mkRat (83389) 100000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut15_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox14 bittt_node_rmpppmmmmpppppStage0CutData15 = some bittt_node_rmpppmmmmpppppStage0CutBox15 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData16 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox16 : Box := [((mkRat (347) 500), (mkRat (190911) 250000)), ((mkRat (81349) 200000), (mkRat (190911) 250000)), ((mkRat (15223) 125000), (mkRat (386647) 1000000)), ((mkRat (15223) 125000), (mkRat (9021) 40000)), ((mkRat (128447) 1000000), (mkRat (179213) 500000)), ((mkRat (152363) 500000), (mkRat (53099) 100000)), ((mkRat (380491) 1000000), (mkRat (161711) 200000)), ((mkRat (137261) 1000000), (mkRat (24057) 62500)), ((mkRat (224949) 250000), 1), ((mkRat (522997) 1000000), (mkRat (19503) 25000)), ((mkRat (77957) 100000), (mkRat (859897) 1000000)), ((mkRat (183901) 250000), 1), ((mkRat (84623) 200000), (mkRat (667187) 1000000)), ((mkRat (26367) 40000), (mkRat (83389) 100000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut16_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox15 bittt_node_rmpppmmmmpppppStage0CutData16 = some bittt_node_rmpppmmmmpppppStage0CutBox16 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData17 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 80).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox17 : Box := [((mkRat (347) 500), (mkRat (750707) 1000000)), ((mkRat (81349) 200000), (mkRat (190911) 250000)), ((mkRat (15223) 125000), (mkRat (179109) 500000)), ((mkRat (15223) 125000), (mkRat (9021) 40000)), ((mkRat (128447) 1000000), (mkRat (179213) 500000)), ((mkRat (152363) 500000), (mkRat (53099) 100000)), ((mkRat (380491) 1000000), (mkRat (161711) 200000)), ((mkRat (137261) 1000000), (mkRat (24057) 62500)), ((mkRat (915093) 1000000), 1), ((mkRat (271843) 500000), (mkRat (19503) 25000)), ((mkRat (77957) 100000), (mkRat (171747) 200000)), ((mkRat (183901) 250000), 1), ((mkRat (84623) 200000), (mkRat (667187) 1000000)), ((mkRat (26367) 40000), (mkRat (83389) 100000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut17_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox16 bittt_node_rmpppmmmmpppppStage0CutData17 = some bittt_node_rmpppmmmmpppppStage0CutBox17 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData18 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 85).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox18 : Box := [((mkRat (347) 500), (mkRat (750707) 1000000)), ((mkRat (21237) 50000), (mkRat (190911) 250000)), ((mkRat (15223) 125000), (mkRat (179109) 500000)), ((mkRat (15223) 125000), (mkRat (9021) 40000)), ((mkRat (128447) 1000000), (mkRat (41223) 125000)), ((mkRat (152363) 500000), (mkRat (125663) 250000)), ((mkRat (48381) 125000), (mkRat (161711) 200000)), ((mkRat (137261) 1000000), (mkRat (24057) 62500)), ((mkRat (915093) 1000000), 1), ((mkRat (271843) 500000), (mkRat (776261) 1000000)), ((mkRat (77957) 100000), (mkRat (171747) 200000)), ((mkRat (183901) 250000), 1), ((mkRat (84623) 200000), (mkRat (667187) 1000000)), ((mkRat (26367) 40000), (mkRat (83389) 100000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut18_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox17 bittt_node_rmpppmmmmpppppStage0CutData18 = some bittt_node_rmpppmmmmpppppStage0CutBox18 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData19 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 90).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox19 : Box := [((mkRat (347) 500), (mkRat (750707) 1000000)), ((mkRat (21237) 50000), (mkRat (190911) 250000)), ((mkRat (15223) 125000), (mkRat (179109) 500000)), ((mkRat (15223) 125000), (mkRat (9021) 40000)), ((mkRat (13029) 100000), (mkRat (41223) 125000)), ((mkRat (153101) 500000), (mkRat (125663) 250000)), ((mkRat (48381) 125000), (mkRat (161711) 200000)), ((mkRat (17517) 125000), (mkRat (353091) 1000000)), ((mkRat (915093) 1000000), 1), ((mkRat (271843) 500000), (mkRat (776261) 1000000)), ((mkRat (77957) 100000), (mkRat (171747) 200000)), ((mkRat (183901) 250000), 1), ((mkRat (84623) 200000), (mkRat (667187) 1000000)), ((mkRat (26367) 40000), (mkRat (822837) 1000000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut19_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox18 bittt_node_rmpppmmmmpppppStage0CutData19 = some bittt_node_rmpppmmmmpppppStage0CutBox19 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData20 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 95).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox20 : Box := [((mkRat (347) 500), (mkRat (750707) 1000000)), ((mkRat (21237) 50000), (mkRat (750707) 1000000)), ((mkRat (15223) 125000), (mkRat (179109) 500000)), ((mkRat (15223) 125000), (mkRat (9021) 40000)), ((mkRat (13029) 100000), (mkRat (41223) 125000)), ((mkRat (153223) 500000), (mkRat (125663) 250000)), ((mkRat (48381) 125000), (mkRat (158563) 200000)), ((mkRat (17517) 125000), (mkRat (353091) 1000000)), ((mkRat (915093) 1000000), 1), ((mkRat (271843) 500000), (mkRat (776261) 1000000)), ((mkRat (77957) 100000), (mkRat (171747) 200000)), ((mkRat (183901) 250000), 1), ((mkRat (84623) 200000), (mkRat (646143) 1000000)), ((mkRat (171509) 250000), (mkRat (822837) 1000000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut20_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox19 bittt_node_rmpppmmmmpppppStage0CutData20 = some bittt_node_rmpppmmmmpppppStage0CutBox20 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppStage0CutData21 : List Cut := (bittt_node_rmpppmmmmpppppStage0.coordinate.updates.drop 100).take 5
def bittt_node_rmpppmmmmpppppStage0CutBox21 : Box := [((mkRat (347) 500), (mkRat (750707) 1000000)), ((mkRat (21237) 50000), (mkRat (750707) 1000000)), ((mkRat (15223) 125000), (mkRat (354359) 1000000)), ((mkRat (15223) 125000), (mkRat (9021) 40000)), ((mkRat (13029) 100000), (mkRat (41223) 125000)), ((mkRat (153223) 500000), (mkRat (125663) 250000)), ((mkRat (48381) 125000), (mkRat (158563) 200000)), ((mkRat (17517) 125000), (mkRat (353091) 1000000)), ((mkRat (230417) 250000), 1), ((mkRat (271843) 500000), (mkRat (776261) 1000000)), ((mkRat (77957) 100000), (mkRat (428951) 500000)), ((mkRat (759071) 1000000), 1), ((mkRat (86883) 200000), (mkRat (646143) 1000000)), ((mkRat (171509) 250000), (mkRat (822837) 1000000))]
theorem bittt_node_rmpppmmmmpppppStage0Cut21_checked : fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0CutBox20 bittt_node_rmpppmmmmpppppStage0CutData21 = some bittt_node_rmpppmmmmpppppStage0CutBox21 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0.coordinate.updates = some bittt_node_rmpppmmmmpppppStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppppStage0CutData1 ++ (bittt_node_rmpppmmmmpppppStage0CutData2 ++ (bittt_node_rmpppmmmmpppppStage0CutData3 ++ (bittt_node_rmpppmmmmpppppStage0CutData4 ++ (bittt_node_rmpppmmmmpppppStage0CutData5 ++ (bittt_node_rmpppmmmmpppppStage0CutData6 ++ (bittt_node_rmpppmmmmpppppStage0CutData7 ++ (bittt_node_rmpppmmmmpppppStage0CutData8 ++ (bittt_node_rmpppmmmmpppppStage0CutData9 ++ (bittt_node_rmpppmmmmpppppStage0CutData10 ++ (bittt_node_rmpppmmmmpppppStage0CutData11 ++ (bittt_node_rmpppmmmmpppppStage0CutData12 ++ (bittt_node_rmpppmmmmpppppStage0CutData13 ++ (bittt_node_rmpppmmmmpppppStage0CutData14 ++ (bittt_node_rmpppmmmmpppppStage0CutData15 ++ (bittt_node_rmpppmmmmpppppStage0CutData16 ++ (bittt_node_rmpppmmmmpppppStage0CutData17 ++ (bittt_node_rmpppmmmmpppppStage0CutData18 ++ (bittt_node_rmpppmmmmpppppStage0CutData19 ++ (bittt_node_rmpppmmmmpppppStage0CutData20 ++ (bittt_node_rmpppmmmmpppppStage0CutData21))))))))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmpppppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppppStage0CutBox21 = bittt_node_rmpppmmmmpppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0Input updates = some bittt_node_rmpppmmmmpppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut14_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut15_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut16_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut17_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut18_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut19_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppppStage0Cut20_checked (bittt_node_rmpppmmmmpppppStage0Cut21_checked))))))))))))))))))))))

theorem bittt_node_rmpppmmmmpppppStage0Coordinate_checked :
    bittt_node_rmpppmmmmpppppStage0.coordinate.check .bittt bittt_node_rmpppmmmmpppppStage0Input bittt_node_rmpppmmmmpppppStage0Facts5 bittt_node_rmpppmmmmpppppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppppStage0Factors_checked bittt_node_rmpppmmmmpppppStage0Cuts_checked

theorem bittt_node_rmpppmmmmpppppStage0_checked : bittt_node_rmpppmmmmpppppStage0.check .bittt bittt_node_rmpppmmmmpppppStage0Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppppStage0Signs_checked bittt_node_rmpppmmmmpppppStage0Area_checked (bittt_node_rmpppmmmmpppppStage0Records_eq ▸ bittt_node_rmpppmmmmpppppStage0Coordinate_checked)

def bittt_node_rmpppmmmmpppppEndInput : Box := [((mkRat (347) 500), (mkRat (750707) 1000000)), ((mkRat (21237) 50000), (mkRat (750707) 1000000)), ((mkRat (15223) 125000), (mkRat (354359) 1000000)), ((mkRat (15223) 125000), (mkRat (9021) 40000)), ((mkRat (13029) 100000), (mkRat (41223) 125000)), ((mkRat (153223) 500000), (mkRat (125663) 250000)), ((mkRat (48381) 125000), (mkRat (158563) 200000)), ((mkRat (17517) 125000), (mkRat (353091) 1000000)), ((mkRat (230417) 250000), 1), ((mkRat (271843) 500000), (mkRat (776261) 1000000)), ((mkRat (77957) 100000), (mkRat (428951) 500000)), ((mkRat (759071) 1000000), 1), ((mkRat (86883) 200000), (mkRat (646143) 1000000)), ((mkRat (171509) 250000), (mkRat (822837) 1000000))]

def bittt_node_rmpppmmmmpppppEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmpppmmmmpppppEndSignData1 : List SignStep := (bittt_node_rmpppmmmmpppppEnd.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppppEndFacts1 : List SFact := bittt_node_rmpppmmmmpppppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppppEndFacts0
theorem bittt_node_rmpppmmmmpppppEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppppEndInput bittt_node_rmpppmmmmpppppEndFacts0 bittt_node_rmpppmmmmpppppEndSignData1 = some bittt_node_rmpppmmmmpppppEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppEndSignData2 : List SignStep := (bittt_node_rmpppmmmmpppppEnd.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppppEndFacts2 : List SFact := bittt_node_rmpppmmmmpppppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppppEndFacts1
theorem bittt_node_rmpppmmmmpppppEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppppEndInput bittt_node_rmpppmmmmpppppEndFacts1 bittt_node_rmpppmmmmpppppEndSignData2 = some bittt_node_rmpppmmmmpppppEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppEndSignData3 : List SignStep := (bittt_node_rmpppmmmmpppppEnd.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppppEndFacts3 : List SFact := bittt_node_rmpppmmmmpppppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppppEndFacts2
theorem bittt_node_rmpppmmmmpppppEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppppEndInput bittt_node_rmpppmmmmpppppEndFacts2 bittt_node_rmpppmmmmpppppEndSignData3 = some bittt_node_rmpppmmmmpppppEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppEndSignData4 : List SignStep := (bittt_node_rmpppmmmmpppppEnd.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppppEndFacts4 : List SFact := bittt_node_rmpppmmmmpppppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppppEndFacts3
theorem bittt_node_rmpppmmmmpppppEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppppEndInput bittt_node_rmpppmmmmpppppEndFacts3 bittt_node_rmpppmmmmpppppEndSignData4 = some bittt_node_rmpppmmmmpppppEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppppEndSignData5 : List SignStep := (bittt_node_rmpppmmmmpppppEnd.signs.drop 32).take 8
def bittt_node_rmpppmmmmpppppEndFacts5 : List SFact := bittt_node_rmpppmmmmpppppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppppEndFacts4
theorem bittt_node_rmpppmmmmpppppEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppppEndInput bittt_node_rmpppmmmmpppppEndFacts4 bittt_node_rmpppmmmmpppppEndSignData5 = some bittt_node_rmpppmmmmpppppEndFacts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppppEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppppEndInput bittt_node_rmpppmmmmpppppEndFacts0 bittt_node_rmpppmmmmpppppEnd.signs = some bittt_node_rmpppmmmmpppppEndFacts5 := by
  let chunks := bittt_node_rmpppmmmmpppppEndSignData1 ++ (bittt_node_rmpppmmmmpppppEndSignData2 ++ (bittt_node_rmpppmmmmpppppEndSignData3 ++ (bittt_node_rmpppmmmmpppppEndSignData4 ++ (bittt_node_rmpppmmmmpppppEndSignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppppEndInput bittt_node_rmpppmmmmpppppEndFacts0 steps = some bittt_node_rmpppmmmmpppppEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppppEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmmmpppppEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmmmpppppEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmmmpppppEndSigns4_checked (bittt_node_rmpppmmmmpppppEndSigns5_checked)))))

theorem bittt_node_rmpppmmmmpppppEnd_checked : bittt_node_rmpppmmmmpppppEnd.check .bittt bittt_node_rmpppmmmmpppppEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmpppmmmmpppppEndSigns_checked
  decide +kernel

def bittt_node_rmpppmmmmppppp : Branch :=
  .refine bittt_node_rmpppmmmmpppppStage0 (.geometry bittt_node_rmpppmmmmpppppEnd)

theorem bittt_node_rmpppmmmmppppp_checked : bittt_node_rmpppmmmmppppp.check .bittt [((mkRat (347) 500), 1), ((mkRat (310337) 1000000), (mkRat (976229) 1000000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (3877) 12500)), ((mkRat (15001) 125000), (mkRat (599717) 1000000)), ((mkRat (4538) 15625), (mkRat (390903) 500000)), ((mkRat (150231) 500000), (mkRat (907) 1000)), ((mkRat (121623) 1000000), (mkRat (589537) 1000000)), ((mkRat (797251) 1000000), 1), ((mkRat (467733) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (440903) 500000)), ((mkRat (121133) 200000), 1), ((mkRat (345839) 1000000), (mkRat (799961) 1000000)), ((mkRat (49653) 125000), (mkRat (864609) 1000000))] (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  change bittt_node_rmpppmmmmpppppStage0.check .bittt bittt_node_rmpppmmmmpppppStage0Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) && (bittt_node_rmpppmmmmpppppEnd.check .bittt bittt_node_rmpppmmmmpppppEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true
  rw [bittt_node_rmpppmmmmpppppStage0_checked, bittt_node_rmpppmmmmpppppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
