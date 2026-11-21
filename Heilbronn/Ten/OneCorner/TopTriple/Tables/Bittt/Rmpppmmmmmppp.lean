module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmmmppp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmmpppStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-2178444513) 14171875000)),
    .box (0, 4, 6) false ((mkRat (-23693597781) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-2126672067) 62500000000)),
    .box (1, 2, 9) true ((mkRat (44052965881) 500000000000)),
    .box (1, 5, 8) true ((mkRat (1859620719) 50000000000)),
    .box (1, 5, 9) true ((mkRat (82127306937) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (43186237083) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (76947481773) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-167668833801) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (4506759839) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-16356759273) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (8078860628147) 181400000000000)),
    .box (4, 5, 7) true ((mkRat (-17658768733) 250000000000)),
    .box (4, 5, 9) true ((mkRat (58392434261) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-4808113647) 250000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 8, ((5, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 2, ((2, 7, 9), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 1, 6), [5], 9, ((1, 6, 9), true)⟩ false ((mkRat (690509) 1000000)),
    .capacity ⟨(1, 4, 5), [], 6, ((4, 5, 6), true)⟩ false ((mkRat (31431821883) 125000000000)),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .mesh (0, 4, 7, 9, 5, 6) true],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (694899) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (16118314173) 125000000000))),
    (.floor (0, 3, 4) true, ((mkRat (95266909697) 113375000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (198447) 500000))),
    (.cap (0, 1, 6) false .box, ((mkRat (690509) 1000000))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (990577891) 1000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (344877375919) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (239834821) 250000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (821804833) 1000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (89534547557) 113375000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (85291469057) 113375000000)))], #[⟨.relation (.fan (0, 4, 7) 5), [50, 38, 8], ⟨areaIndex (0, 5, 7), false, ((mkRat (29367) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [50, 39, 16], ⟨areaIndex (0, 4, 6), false, ((mkRat (29367) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [50, 41, 20], ⟨areaIndex (0, 4, 9), false, ((mkRat (29367) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [8, 3, 1, 14, 50], ⟨areaIndex (0, 1, 5), true, ((mkRat (23581) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 16, 7, 9, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (21701) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 19, 7, 11, 50], ⟨areaIndex (0, 3, 8), true, ((mkRat (77913) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [24, 57, 29, 0, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (21259) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [35, 0, 60, 58, 49], ⟨areaIndex (1, 3, 6), true, ((mkRat (55207) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [31, 6, 33, 4, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (138367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 28, 6, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (2309) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [33, 11, 40, 6, 50], ⟨areaIndex (3, 4, 8), true, ((mkRat (28329) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [40, 12, 41, 11, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (23581) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [35, 1, 29, 6, 61, 8, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (165259) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 5), [63, 14, 25, 62, 66, 10, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (38021) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [66, 16, 35, 3, 29, 62, 54], ⟨areaIndex (1, 3, 6), true, ((mkRat (31593) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [67, 16, 37, 62, 35, 10, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (7293) 40000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [33, 21, 41, 59, 34, 19, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (49207) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [33, 57, 10, 66, 62, 25, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (176859) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [33, 2, 10, 68, 62, 26, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (222813) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [16, 64, 19, 69, 17, 33, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (52071) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 41, 62, 28, 3, 34, 56], ⟨areaIndex (1, 3, 7), true, ((mkRat (60457) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [63, 13, 6, 29, 1, 35, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (50269) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [33, 13, 10, 35, 62, 75, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (1836) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [29, 57, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (70081) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [72, 47, 16], ⟨areaIndex (0, 1, 6), false, ((mkRat (684187) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [33, 6, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (79971) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 58, 13], ⟨areaIndex (0, 3, 5), true, ((mkRat (58901) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [75, 8, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (143269) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [13, 16, 76], ⟨areaIndex (0, 5, 7), true, ((mkRat (18969) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [16, 17, 73], ⟨areaIndex (0, 7, 8), true, ((mkRat (145071) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 70, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (142207) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [44, 66, 80, 57, 12, 28, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (61869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [78, 29, 13, 57, 6, 63, 69], ⟨areaIndex (3, 4, 5), true, ((mkRat (246669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [47, 72, 16, 77, 0, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (109461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 86, 8, 80, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (650909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [48, 86, 8, 80, 83, 36, 40], ⟨areaIndex (5, 7, 8), true, ((mkRat (142091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [88, 35, 13, 87, 3, 74, 71], ⟨areaIndex (1, 6, 7), true, ((mkRat (260029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [88, 35, 13, 87, 10, 84, 38], ⟨areaIndex (4, 6, 7), true, ((mkRat (178749) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [88, 35, 13, 87, 83, 36, 89], ⟨areaIndex (6, 7, 8), true, ((mkRat (64711) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [88, 35, 13, 87, 20, 70, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (30087) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [50, 38, 82, 8, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (96699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [50, 91, 16, 81, 45, 47], ⟨areaIndex (0, 1, 6), false, ((mkRat (142221) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [50, 91, 16, 81, 6, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (12923) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [50, 91, 16, 81, 50], ⟨areaIndex (0, 4, 6), false, ((mkRat (254421) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 65, 21, 12, 79, 84, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (15293) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [54, 76, 16, 13, 4, 30, 31], ⟨areaIndex (2, 3, 6), true, ((mkRat (122451) 1000000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [8], ⟨areaIndex (0, 4, 7), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [35, 96, 13], ⟨areaIndex (0, 3, 5), true, ((mkRat (31523) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [85, 8, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (154869) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [16, 17, 92], ⟨areaIndex (0, 7, 8), true, ((mkRat (157711) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [16, 18, 93], ⟨areaIndex (0, 7, 9), true, ((mkRat (76587) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [99, 32, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (308451) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 98, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (38543) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [41, 85, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (154869) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [40, 102, 41, 11, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (12163) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [35, 1, 29, 6, 68, 8, 97], ⟨areaIndex (1, 3, 5), true, ((mkRat (49861) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [29, 100, 76, 1, 90, 8, 97], ⟨areaIndex (1, 5, 7), true, ((mkRat (27437) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [109, 16, 35, 3, 29, 79, 54], ⟨areaIndex (1, 3, 6), true, ((mkRat (83397) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [86, 16, 75, 79, 35, 100, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (196817) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 41, 79, 28, 3, 34, 56], ⟨areaIndex (1, 3, 7), true, ((mkRat (49049) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [106, 13, 100, 35, 79, 75, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (15311) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [106, 6, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (94643) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [107, 50, 8], ⟨areaIndex (0, 5, 7), false, ((mkRat (278301) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [41, 50, 104], ⟨areaIndex (0, 4, 9), false, ((mkRat (69999) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [13, 16, 114], ⟨areaIndex (0, 5, 7), true, ((mkRat (38561) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [44, 109, 101, 94, 102, 28, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (136227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [95, 29, 13, 94, 6, 63, 112], ⟨areaIndex (3, 4, 5), true, ((mkRat (269321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 120, 8, 101, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (628257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [48, 120, 8, 101, 103, 36, 40], ⟨areaIndex (5, 7, 8), true, ((mkRat (2398) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [121, 35, 13, 96, 3, 113, 110], ⟨areaIndex (1, 6, 7), true, ((mkRat (293547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [121, 35, 13, 96, 100, 106, 107], ⟨areaIndex (4, 6, 7), true, ((mkRat (384877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [121, 35, 13, 96, 103, 36, 122], ⟨areaIndex (6, 7, 8), true, ((mkRat (138363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [121, 35, 13, 96, 104, 98, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (5157) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [50, 107, 118, 8, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (48591) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [50, 124, 16, 81, 45, 47], ⟨areaIndex (0, 1, 6), false, ((mkRat (108069) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [50, 124, 16, 81, 6, 115], ⟨areaIndex (0, 3, 6), true, ((mkRat (68997) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [50, 124, 16, 81, 50], ⟨areaIndex (0, 4, 6), false, ((mkRat (481463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 108, 21, 102, 115, 106, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (12877) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [116, 114, 16, 13, 4, 105, 31], ⟨areaIndex (2, 3, 6), true, ((mkRat (64499) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [35, 129, 13], ⟨areaIndex (0, 3, 5), true, ((mkRat (161997) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [119, 8, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (322227) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [16, 17, 125], ⟨areaIndex (0, 7, 8), true, ((mkRat (324363) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [16, 18, 126], ⟨areaIndex (0, 7, 9), true, ((mkRat (12597) 40000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [132, 32, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (157499) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 131, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (31477) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [41, 119, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (322227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 28, 6, 117], ⟨areaIndex (1, 3, 4), true, ((mkRat (154993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [40, 134, 41, 11, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (49257) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 8⟩), [40, 16, 124, 135, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (69573) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [35, 1, 29, 6, 111, 8, 130], ⟨areaIndex (1, 3, 5), true, ((mkRat (212491) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [29, 100, 114, 1, 123, 8, 130], ⟨areaIndex (1, 5, 7), true, ((mkRat (47883) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [143, 16, 35, 3, 29, 115, 116], ⟨areaIndex (1, 3, 6), true, ((mkRat (11443) 62500))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [120, 16, 75, 115, 35, 100, 116], ⟨areaIndex (3, 4, 6), true, ((mkRat (216771) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [140, 5, 6, 22, 1, 137, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (63713) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 41, 115, 28, 3, 34, 117], ⟨areaIndex (1, 3, 7), true, ((mkRat (52419) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [140, 13, 6, 29, 1, 35, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (101209) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [138, 13, 100, 35, 115, 149, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (63099) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [138, 6, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (3058) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [149, 8, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (287209) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [139, 50, 8], ⟨areaIndex (0, 5, 7), false, ((mkRat (544113) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [41, 50, 136], ⟨areaIndex (0, 4, 9), false, ((mkRat (110283) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [13, 16, 150], ⟨areaIndex (0, 5, 7), true, ((mkRat (156099) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [16, 17, 142], ⟨areaIndex (0, 7, 8), true, ((mkRat (162573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [44, 143, 133, 127, 134, 28, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (35427) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [128, 29, 13, 127, 6, 140, 146], ⟨areaIndex (3, 4, 5), true, ((mkRat (5681) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 158, 8, 133, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (76691) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [48, 146, 152, 129, 156, 36, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (143801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [159, 35, 13, 129, 3, 148, 144], ⟨areaIndex (1, 6, 7), true, ((mkRat (311759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [159, 35, 13, 129, 100, 138, 139], ⟨areaIndex (4, 6, 7), true, ((mkRat (393549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [159, 35, 13, 129, 136, 131, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (66031) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [50, 139, 155, 8, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (48771) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [50, 139, 155, 8, 48, 138], ⟨areaIndex (3, 4, 5), false, ((mkRat (67709) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [50, 162, 16, 152, 45, 47], ⟨areaIndex (0, 1, 6), false, ((mkRat (106261) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [50, 162, 16, 152, 6, 151], ⟨areaIndex (0, 3, 6), true, ((mkRat (2801) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [50, 162, 16, 152, 50], ⟨areaIndex (0, 4, 6), false, ((mkRat (472791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 141, 21, 134, 151, 138, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (130409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [153, 150, 16, 13, 4, 137, 31], ⟨areaIndex (2, 3, 6), true, ((mkRat (130943) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [35, 167, 13], ⟨areaIndex (0, 3, 5), true, ((mkRat (6521) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [157, 8, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (81927) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [16, 17, 160], ⟨areaIndex (0, 7, 8), true, ((mkRat (329801) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [16, 18, 163], ⟨areaIndex (0, 7, 9), true, ((mkRat (159031) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [170, 32, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (316943) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 169, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (316409) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [41, 157, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (81927) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 28, 6, 154], ⟨areaIndex (1, 3, 4), true, ((mkRat (39351) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [40, 172, 41, 11, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (49523) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [175, 8, 147, 171, 165], ⟨areaIndex (0, 2, 5), true, ((mkRat (131117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 8⟩), [40, 16, 162, 173, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (144309) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [35, 1, 29, 6, 145, 8, 168], ⟨areaIndex (1, 3, 5), true, ((mkRat (109797) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [29, 100, 150, 1, 161, 8, 168], ⟨areaIndex (1, 5, 7), true, ((mkRat (124059) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [182, 16, 35, 3, 29, 151, 153], ⟨areaIndex (1, 3, 6), true, ((mkRat (189603) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [158, 16, 149, 151, 35, 100, 153], ⟨areaIndex (3, 4, 6), true, ((mkRat (225693) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [178, 180, 6, 22, 1, 175, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (6413) 50000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 41, 151, 28, 3, 34, 154], ⟨areaIndex (1, 3, 7), true, ((mkRat (53451) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [178, 13, 6, 29, 1, 35, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (101433) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [176, 13, 100, 35, 151, 188, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (127053) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [176, 6, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (197351) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [188, 8, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (287433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [177, 50, 8], ⟨areaIndex (0, 5, 7), false, ((mkRat (67329) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [41, 50, 174], ⟨areaIndex (0, 4, 9), false, ((mkRat (274139) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [13, 16, 189], ⟨areaIndex (0, 5, 7), true, ((mkRat (313053) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [16, 17, 181], ⟨areaIndex (0, 7, 8), true, ((mkRat (330309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [44, 182, 171, 164, 172, 28, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (7227) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [166, 29, 13, 164, 6, 178, 185], ⟨areaIndex (3, 4, 5), true, ((mkRat (4523) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 197, 8, 171, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (304053) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [48, 185, 191, 167, 195, 36, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (36767) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [198, 35, 13, 167, 3, 187, 183], ⟨areaIndex (1, 6, 7), true, ((mkRat (63847) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [198, 35, 13, 167, 100, 176, 177], ⟨areaIndex (4, 6, 7), true, ((mkRat (7931) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [198, 35, 13, 167, 174, 169, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (6657) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [50, 177, 194, 8, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (781) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [50, 177, 194, 8, 48, 176], ⟨areaIndex (3, 4, 5), false, ((mkRat (54063) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [50, 201, 16, 191, 45, 47], ⟨areaIndex (0, 1, 6), false, ((mkRat (528177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [50, 201, 16, 191, 6, 190], ⟨areaIndex (0, 3, 6), true, ((mkRat (140587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [50, 201, 16, 191, 50], ⟨areaIndex (0, 4, 6), false, ((mkRat (46979) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 179, 21, 172, 190, 176, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (65429) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [192, 189, 16, 13, 4, 175, 31], ⟨areaIndex (2, 3, 6), true, ((mkRat (26333) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [29, 203, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (2269) 8000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [200, 210, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (34793) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [35, 206, 13], ⟨areaIndex (0, 3, 5), true, ((mkRat (326587) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [196, 8, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (16527) 50000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [16, 17, 199], ⟨areaIndex (0, 7, 8), true, ((mkRat (83267) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [16, 18, 202], ⟨areaIndex (0, 7, 9), true, ((mkRat (15957) 50000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [209, 32, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (63533) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 208, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (158429) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [41, 196, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (16527) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [8, 211, 1, 194, 50], ⟨areaIndex (0, 1, 5), true, ((mkRat (19561) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 28, 6, 193], ⟨areaIndex (1, 3, 4), true, ((mkRat (31661) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [40, 213, 41, 11, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (2483) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [216, 8, 186, 212, 204], ⟨areaIndex (0, 2, 5), true, ((mkRat (1057) 8000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [35, 1, 29, 6, 184, 8, 207], ⟨areaIndex (1, 3, 5), true, ((mkRat (222287) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [29, 100, 189, 1, 200, 8, 207], ⟨areaIndex (1, 5, 7), true, ((mkRat (31419) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [223, 16, 35, 211, 29, 190, 192], ⟨areaIndex (1, 3, 6), true, ((mkRat (192601) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [197, 16, 188, 190, 35, 100, 192], ⟨areaIndex (3, 4, 6), true, ((mkRat (57329) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [220, 222, 6, 22, 1, 216, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (25721) 200000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 41, 190, 28, 211, 34, 193], ⟨areaIndex (1, 3, 7), true, ((mkRat (134689) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [220, 13, 6, 29, 1, 35, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (101517) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [217, 13, 100, 35, 190, 229, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (127279) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [29, 219, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (56761) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [200, 231, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (17401) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [217, 6, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (989) 5000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [229, 8, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (287517) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [218, 50, 8], ⟨areaIndex (0, 5, 7), false, ((mkRat (2679) 5000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [41, 50, 215], ⟨areaIndex (0, 4, 9), false, ((mkRat (342) 625))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [13, 16, 230], ⟨areaIndex (0, 5, 7), true, ((mkRat (313279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [44, 223, 212, 219, 213, 28, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (72901) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [205, 29, 13, 219, 6, 220, 226], ⟨areaIndex (3, 4, 5), true, ((mkRat (58307) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 239, 8, 212, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (606043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [48, 226, 234, 206, 214, 36, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (5943) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [240, 35, 13, 206, 232, 228, 224], ⟨areaIndex (1, 6, 7), true, ((mkRat (322357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [240, 35, 13, 206, 100, 217, 218], ⟨areaIndex (4, 6, 7), true, ((mkRat (198883) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [240, 35, 13, 206, 215, 208, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (133511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [50, 218, 237, 8, 1, 232], ⟨areaIndex (0, 1, 5), true, ((mkRat (19569) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [50, 218, 237, 8, 48, 217], ⟨areaIndex (3, 4, 5), false, ((mkRat (540353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [50, 243, 16, 234, 45, 47], ⟨areaIndex (0, 1, 6), false, ((mkRat (526909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [50, 243, 16, 234, 6, 233], ⟨areaIndex (0, 3, 6), true, ((mkRat (140739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [50, 243, 16, 234, 50], ⟨areaIndex (0, 4, 6), false, ((mkRat (234287) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 221, 21, 213, 233, 217, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (65499) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [235, 230, 16, 13, 4, 216, 31], ⟨areaIndex (2, 3, 6), true, ((mkRat (26399) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 222, 245], ⟨areaIndex (0, 1, 2), true, ((mkRat (32297) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [29, 245, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (56769) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [242, 253, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (349601) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [35, 248, 13], ⟨areaIndex (0, 3, 5), true, ((mkRat (326739) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [238, 8, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (165901) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [16, 17, 241], ⟨areaIndex (0, 7, 8), true, ((mkRat (13383) 40000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [16, 18, 244], ⟨areaIndex (0, 7, 9), true, ((mkRat (319511) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [251, 32, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (63599) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 250, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (158499) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [41, 238, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (165901) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [8, 254, 1, 237, 50], ⟨areaIndex (0, 1, 5), true, ((mkRat (98151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 28, 6, 236], ⟨areaIndex (1, 3, 4), true, ((mkRat (19827) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [40, 256, 41, 11, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (99443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [259, 8, 227, 255, 246], ⟨areaIndex (0, 2, 5), true, ((mkRat (66247) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [35, 1, 29, 6, 225, 8, 249], ⟨areaIndex (1, 3, 5), true, ((mkRat (111729) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [29, 100, 230, 1, 242, 8, 249], ⟨areaIndex (1, 5, 7), true, ((mkRat (252669) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [266, 16, 35, 254, 29, 233, 235], ⟨areaIndex (1, 3, 6), true, ((mkRat (2431) 12500))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [239, 16, 229, 233, 35, 100, 235], ⟨areaIndex (3, 4, 6), true, ((mkRat (115501) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [255, 23, 35, 252, 248, 22, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (18617) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [263, 265, 6, 22, 1, 259, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (25747) 200000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 41, 233, 28, 254, 34, 236], ⟨areaIndex (1, 3, 7), true, ((mkRat (270553) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [263, 270, 6, 29, 1, 35, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (101559) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [260, 270, 100, 35, 233, 273, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (63687) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [29, 262, 270], ⟨areaIndex (0, 1, 6), true, ((mkRat (71059) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [242, 275, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (699593) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [260, 6, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (9897) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 248, 270], ⟨areaIndex (0, 3, 5), true, ((mkRat (40853) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [273, 8, 270], ⟨areaIndex (0, 4, 6), true, ((mkRat (71911) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [261, 50, 8], ⟨areaIndex (0, 5, 7), false, ((mkRat (267269) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [41, 50, 258], ⟨areaIndex (0, 4, 9), false, ((mkRat (546829) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [270, 16, 274], ⟨areaIndex (0, 5, 7), true, ((mkRat (313459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [44, 266, 278, 262, 256, 28, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (73181) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [247, 29, 270, 262, 6, 263, 269], ⟨areaIndex (3, 4, 5), true, ((mkRat (146207) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 284, 8, 278, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (151291) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [48, 269, 279, 248, 257, 36, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (29867) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [285, 35, 270, 248, 276, 272, 267], ⟨areaIndex (1, 6, 7), true, ((mkRat (324101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [285, 35, 270, 248, 100, 260, 261], ⟨areaIndex (4, 6, 7), true, ((mkRat (199133) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [285, 35, 270, 248, 258, 250, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (66827) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [50, 261, 282, 8, 1, 276], ⟨areaIndex (0, 1, 5), true, ((mkRat (98207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [50, 261, 282, 8, 48, 260], ⟨areaIndex (3, 4, 5), false, ((mkRat (270077) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [50, 288, 16, 279, 45, 47], ⟨areaIndex (0, 1, 6), false, ((mkRat (131597) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [50, 288, 16, 279, 6, 277], ⟨areaIndex (0, 3, 6), true, ((mkRat (140807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [50, 288, 16, 279, 50], ⟨areaIndex (0, 4, 6), false, ((mkRat (234037) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 264, 21, 256, 277, 260, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (131047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [280, 274, 16, 270, 4, 259, 31], ⟨areaIndex (2, 3, 6), true, ((mkRat (26429) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 265, 290], ⟨areaIndex (0, 1, 2), true, ((mkRat (323701) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [29, 290, 270], ⟨areaIndex (0, 1, 6), true, ((mkRat (71073) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [287, 298, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (701393) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [35, 293, 270], ⟨areaIndex (0, 3, 5), true, ((mkRat (81723) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [283, 8, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (166181) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [16, 17, 286], ⟨areaIndex (0, 7, 8), true, ((mkRat (67067) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [16, 18, 289], ⟨areaIndex (0, 7, 9), true, ((mkRat (159827) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [296, 32, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (63629) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 295, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (317047) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [41, 283, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (166181) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [8, 299, 1, 282, 50], ⟨areaIndex (0, 1, 5), true, ((mkRat (98381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 28, 6, 281], ⟨areaIndex (1, 3, 4), true, ((mkRat (39681) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [40, 301, 41, 11, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (99497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [304, 8, 271, 300, 291], ⟨areaIndex (0, 2, 5), true, ((mkRat (33171) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [35, 1, 29, 6, 268, 8, 294], ⟨areaIndex (1, 3, 5), true, ((mkRat (224071) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [29, 100, 274, 1, 287, 8, 294], ⟨areaIndex (1, 5, 7), true, ((mkRat (31663) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [311, 16, 35, 299, 29, 277, 280], ⟨areaIndex (1, 3, 6), true, ((mkRat (48863) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [284, 16, 273, 277, 35, 100, 280], ⟨areaIndex (3, 4, 6), true, ((mkRat (115871) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [300, 23, 35, 297, 293, 22, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (93197) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [308, 310, 6, 22, 1, 304, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (128793) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 41, 277, 28, 299, 34, 281], ⟨areaIndex (1, 3, 7), true, ((mkRat (271133) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [308, 315, 6, 29, 1, 35, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (101587) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [305, 315, 100, 35, 277, 318, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (63717) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [29, 307, 315], ⟨areaIndex (0, 1, 6), true, ((mkRat (142289) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [287, 320, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (701679) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [305, 6, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (197989) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 293, 315], ⟨areaIndex (0, 3, 5), true, ((mkRat (81751) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [318, 8, 315], ⟨areaIndex (0, 4, 6), true, ((mkRat (35973) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [306, 50, 8], ⟨areaIndex (0, 5, 7), false, ((mkRat (266989) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [41, 50, 303], ⟨areaIndex (0, 4, 9), false, ((mkRat (273343) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [315, 16, 319], ⟨areaIndex (0, 5, 7), true, ((mkRat (313631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [44, 311, 323, 307, 301, 28, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (73317) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [292, 29, 315, 307, 6, 308, 314], ⟨areaIndex (3, 4, 5), true, ((mkRat (58557) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 329, 8, 323, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (604793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [48, 314, 324, 293, 302, 36, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (149693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [330, 35, 315, 293, 321, 317, 312], ⟨areaIndex (1, 6, 7), true, ((mkRat (162499) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [330, 35, 315, 293, 100, 305, 306], ⟨areaIndex (4, 6, 7), true, ((mkRat (199239) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [330, 35, 315, 293, 303, 295, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (26743) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [50, 306, 327, 8, 1, 321], ⟨areaIndex (0, 1, 5), true, ((mkRat (3937) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [50, 306, 327, 8, 48, 305], ⟨areaIndex (3, 4, 5), false, ((mkRat (539971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [50, 333, 16, 324, 45, 47], ⟨areaIndex (0, 1, 6), false, ((mkRat (526167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [50, 333, 16, 324, 6, 322], ⟨areaIndex (0, 3, 6), true, ((mkRat (140851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [50, 333, 16, 324, 50], ⟨areaIndex (0, 4, 6), false, ((mkRat (233931) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 309, 21, 301, 322, 305, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (26213) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [325, 319, 16, 315, 4, 304, 31], ⟨areaIndex (2, 3, 6), true, ((mkRat (33053) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 310, 335], ⟨areaIndex (0, 1, 2), true, ((mkRat (324109) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [29, 335, 315], ⟨areaIndex (0, 1, 6), true, ((mkRat (142311) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [332, 343, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (35131) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [35, 338, 315], ⟨areaIndex (0, 3, 5), true, ((mkRat (40881) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [328, 8, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (166317) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [16, 17, 331], ⟨areaIndex (0, 7, 8), true, ((mkRat (335693) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [16, 18, 334], ⟨areaIndex (0, 7, 9), true, ((mkRat (63943) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [341, 32, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (79553) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 340, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (63413) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [41, 328, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (166317) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [8, 344, 1, 327, 50], ⟨areaIndex (0, 1, 5), true, ((mkRat (98517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 28, 6, 326], ⟨areaIndex (1, 3, 4), true, ((mkRat (79383) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [40, 346, 41, 11, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (99523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [349, 8, 316, 345, 336], ⟨areaIndex (0, 2, 5), true, ((mkRat (132813) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [35, 1, 29, 6, 313, 8, 339], ⟨areaIndex (1, 3, 5), true, ((mkRat (44873) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [29, 100, 319, 1, 332, 8, 339], ⟨areaIndex (1, 5, 7), true, ((mkRat (253609) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [356, 16, 35, 344, 29, 322, 325], ⟨areaIndex (1, 3, 6), true, ((mkRat (19593) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [329, 16, 318, 322, 35, 100, 325], ⟨areaIndex (3, 4, 6), true, ((mkRat (23207) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [345, 23, 35, 342, 338, 22, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (93269) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [353, 355, 6, 22, 1, 349, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (64413) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 41, 322, 28, 344, 34, 326], ⟨areaIndex (1, 3, 7), true, ((mkRat (271421) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [353, 360, 6, 29, 1, 35, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (101603) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [350, 360, 100, 35, 322, 363, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (127467) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [29, 352, 360], ⟨areaIndex (0, 1, 6), true, ((mkRat (142393) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [332, 365, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (10981) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [350, 6, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (198007) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 338, 360], ⟨areaIndex (0, 3, 5), true, ((mkRat (4089) 12500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [363, 8, 360], ⟨areaIndex (0, 4, 6), true, ((mkRat (4498) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [351, 50, 8], ⟨areaIndex (0, 5, 7), false, ((mkRat (266853) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [41, 50, 348], ⟨areaIndex (0, 4, 9), false, ((mkRat (4373) 8000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [360, 16, 364], ⟨areaIndex (0, 5, 7), true, ((mkRat (39217) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [44, 356, 368, 352, 346, 28, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (29353) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [337, 29, 360, 352, 6, 353, 359], ⟨areaIndex (3, 4, 5), true, ((mkRat (73237) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 374, 8, 368, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (60463) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [48, 359, 369, 338, 347, 36, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (149857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [375, 35, 360, 338, 366, 362, 357], ⟨areaIndex (1, 6, 7), true, ((mkRat (65089) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [375, 35, 360, 338, 100, 350, 351], ⟨areaIndex (4, 6, 7), true, ((mkRat (24911) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [375, 35, 360, 338, 348, 340, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (133743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [50, 351, 372, 8, 1, 366], ⟨areaIndex (0, 1, 5), true, ((mkRat (98543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [50, 351, 372, 8, 48, 350], ⟨areaIndex (3, 4, 5), false, ((mkRat (539861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [50, 378, 16, 369, 45, 47], ⟨areaIndex (0, 1, 6), false, ((mkRat (105213) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [50, 378, 16, 369, 6, 367], ⟨areaIndex (0, 3, 6), true, ((mkRat (70437) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [50, 378, 16, 369, 50], ⟨areaIndex (0, 4, 6), false, ((mkRat (116941) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 354, 21, 346, 367, 350, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (131073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [370, 364, 16, 360, 4, 349, 31], ⟨areaIndex (2, 3, 6), true, ((mkRat (132243) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 355, 380], ⟨areaIndex (0, 1, 2), true, ((mkRat (81089) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [29, 380, 360], ⟨areaIndex (0, 1, 6), true, ((mkRat (71203) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [377, 388, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (703257) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [35, 383, 360], ⟨areaIndex (0, 3, 5), true, ((mkRat (327143) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [373, 8, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (66553) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [16, 17, 376], ⟨areaIndex (0, 7, 8), true, ((mkRat (335857) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [16, 18, 379], ⟨areaIndex (0, 7, 9), true, ((mkRat (319743) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [386, 32, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (318243) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 385, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (317073) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [41, 373, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (66553) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [8, 389, 1, 372, 50], ⟨areaIndex (0, 1, 5), true, ((mkRat (98589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 28, 6, 371], ⟨areaIndex (1, 3, 4), true, ((mkRat (158783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [40, 391, 41, 11, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (6221) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [394, 8, 361, 390, 381], ⟨areaIndex (0, 2, 5), true, ((mkRat (16611) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [35, 1, 29, 6, 358, 8, 384], ⟨areaIndex (1, 3, 5), true, ((mkRat (224507) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [29, 100, 364, 1, 377, 8, 384], ⟨areaIndex (1, 5, 7), true, ((mkRat (126879) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [401, 16, 35, 389, 29, 367, 370], ⟨areaIndex (1, 3, 6), true, ((mkRat (196169) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [374, 16, 363, 367, 35, 100, 370], ⟨areaIndex (3, 4, 6), true, ((mkRat (116113) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [390, 23, 35, 387, 383, 22, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (1458) 15625))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [398, 400, 6, 22, 1, 394, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (128843) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 41, 367, 28, 389, 34, 371], ⟨areaIndex (1, 3, 7), true, ((mkRat (271563) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [398, 405, 6, 29, 1, 35, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (101611) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [395, 405, 100, 35, 367, 408, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (25497) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [29, 397, 405], ⟨areaIndex (0, 1, 6), true, ((mkRat (284901) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [377, 410, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (351673) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [395, 6, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (39603) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 383, 405], ⟨areaIndex (0, 3, 5), true, ((mkRat (163593) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [408, 8, 405], ⟨areaIndex (0, 4, 6), true, ((mkRat (287923) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [396, 50, 8], ⟨areaIndex (0, 5, 7), false, ((mkRat (21343) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [41, 50, 393], ⟨areaIndex (0, 4, 9), false, ((mkRat (546597) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [405, 16, 409], ⟨areaIndex (0, 5, 7), true, ((mkRat (313797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [44, 401, 413, 397, 391, 28, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (36707) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [382, 29, 405, 397, 6, 398, 404], ⟨areaIndex (3, 4, 5), true, ((mkRat (11721) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 419, 8, 413, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (604553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [48, 404, 414, 383, 392, 36, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (74967) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [420, 35, 405, 383, 411, 407, 402], ⟨areaIndex (1, 6, 7), true, ((mkRat (325667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [420, 35, 405, 383, 100, 395, 396], ⟨areaIndex (4, 6, 7), true, ((mkRat (199311) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [420, 35, 405, 383, 393, 385, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (133757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [50, 396, 417, 8, 1, 411], ⟨areaIndex (0, 1, 5), true, ((mkRat (98603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [50, 396, 417, 8, 48, 395], ⟨areaIndex (3, 4, 5), false, ((mkRat (539797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [50, 423, 16, 414, 45, 47], ⟨areaIndex (0, 1, 6), false, ((mkRat (526017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [50, 423, 16, 414, 6, 412], ⟨areaIndex (0, 3, 6), true, ((mkRat (140887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [50, 423, 16, 414, 50], ⟨areaIndex (0, 4, 6), false, ((mkRat (233859) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 399, 21, 391, 412, 395, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (32769) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [415, 409, 16, 405, 4, 394, 31], ⟨areaIndex (2, 3, 6), true, ((mkRat (66129) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 400, 425], ⟨areaIndex (0, 1, 2), true, ((mkRat (324491) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [29, 425, 405], ⟨areaIndex (0, 1, 6), true, ((mkRat (56983) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [422, 433, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (351791) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [35, 428, 405], ⟨areaIndex (0, 3, 5), true, ((mkRat (327199) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [418, 8, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (83207) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [16, 17, 421], ⟨areaIndex (0, 7, 8), true, ((mkRat (167967) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [16, 18, 424], ⟨areaIndex (0, 7, 9), true, ((mkRat (319757) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [431, 32, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (159129) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 430, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (79269) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [41, 418, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (83207) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [8, 434, 1, 417, 50], ⟨areaIndex (0, 1, 5), true, ((mkRat (49313) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 28, 6, 416], ⟨areaIndex (1, 3, 4), true, ((mkRat (158791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [40, 436, 41, 11, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (49771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [439, 8, 406, 435, 426], ⟨areaIndex (0, 2, 5), true, ((mkRat (13293) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [35, 1, 29, 6, 403, 8, 429], ⟨areaIndex (1, 3, 5), true, ((mkRat (224577) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [419, 16, 408, 412, 35, 100, 415], ⟨areaIndex (3, 4, 6), true, ((mkRat (232301) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [435, 23, 35, 432, 428, 22, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (11667) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [443, 445, 6, 22, 1, 439, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (32213) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [443, 448, 6, 29, 1, 35, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (6351) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [440, 448, 100, 35, 412, 450, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (25499) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 43, 440, 21, 412, 444, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (66371) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [29, 442, 448], ⟨areaIndex (0, 1, 6), true, ((mkRat (142481) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [422, 453, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (703629) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [449, 445, 8], ⟨areaIndex (0, 2, 4), true, ((mkRat (177391) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [440, 6, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (99009) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 428, 448], ⟨areaIndex (0, 3, 5), true, ((mkRat (327223) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [450, 8, 448], ⟨areaIndex (0, 4, 6), true, ((mkRat (17997) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [41, 50, 438], ⟨areaIndex (0, 4, 9), false, ((mkRat (546583) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [448, 16, 451], ⟨areaIndex (0, 5, 7), true, ((mkRat (313831) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 452, 444], ⟨areaIndex (3, 4, 8), true, ((mkRat (81321) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [44, 446, 457, 442, 11, 27, 461], ⟨areaIndex (4, 5, 8), true, ((mkRat (784) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [427, 29, 448, 442, 6, 443, 447], ⟨areaIndex (3, 4, 5), true, ((mkRat (293061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 463, 8, 457, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (604517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [48, 463, 8, 457, 437, 36, 40], ⟨areaIndex (5, 7, 8), true, ((mkRat (164871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [464, 35, 448, 428, 100, 440, 441], ⟨areaIndex (4, 6, 7), true, ((mkRat (99661) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [50, 466, 16, 458, 50], ⟨areaIndex (0, 4, 6), false, ((mkRat (29231) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 444, 21, 436, 456, 440, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (65539) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 455 (0, 2, 4) true, [((mkRat (-177391) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 454 (0, 1, 7) false, [((mkRat (-703629) 1000000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 11 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 36 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 465 (5, 7, 8) true, [((mkRat (-164871) 1000000), []), (1, [4, 9]), (-1, [4, 11]), (-1, [5, 8]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 462 (4, 5, 8) true, [((mkRat (-784) 3125), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 468 (3, 7, 9) true, [((mkRat (-65539) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 41 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 452 (3, 8, 9) true, [((mkRat (-66371) 500000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 460 (0, 5, 7) false, [((mkRat (-313831) 1000000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 16 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 458 (0, 4, 6) false, [((mkRat (-17997) 62500), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 467 (0, 4, 6) false, [((mkRat (29231) 62500), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 436 (0, 4, 9) false, [((mkRat (-83207) 250000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 441 (4, 5, 7) true, [((mkRat (-83207) 250000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 466 (4, 6, 7) true, [((mkRat (-99661) 250000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 438 (0, 7, 9) true, [((mkRat (-319757) 1000000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 42 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [((mkRat (-365211) 500000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [8])]⟩,
    ⟨.endpoint 437 (0, 7, 8) true, [((mkRat (-167967) 500000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 100 (0, 4, 7) false, [((mkRat (-411711) 500000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 31 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 27 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 22 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 35 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 8 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 459 (0, 4, 9) false, [((mkRat (546583) 1000000), []), (1, [3, 13]), (-1, [12])]⟩,
    ⟨.relation (.quad (0, 7, 4, 1) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [0, 3]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 7, 8, 4) [5, 6, 9] false), [((mkRat (-93) 91), []), (-1, [3, 11]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 1, true, ((mkRat (177391) 500000))⟩,
    ⟨1, 0, true, ((mkRat (703629) 1000000))⟩,
    ⟨2, 3, false, ((mkRat (301213) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (150217) 200000))⟩,
    ⟨3, 9, true, ((mkRat (237467) 500000))⟩,
    ⟨4, 11, true, ((mkRat (632869) 1000000))⟩,
    ⟨5, 5, false, ((mkRat (68077) 100000))⟩,
    ⟨6, 12, false, ((mkRat (829297) 1000000))⟩,
    ⟨7, 13, false, ((mkRat (856493) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (199869) 250000))⟩,
    ⟨9, 5, true, ((mkRat (187091) 500000))⟩,
    ⟨10, 7, true, ((mkRat (239603) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (62047) 200000))⟩,
    ⟨12, 6, false, ((mkRat (157509) 250000))⟩,
    ⟨13, 12, true, ((mkRat (378699) 1000000))⟩,
    ⟨14, 5, false, ((mkRat (327277) 500000))⟩,
    ⟨15, 7, false, ((mkRat (529149) 1000000))⟩,
    ⟨16, 13, true, ((mkRat (249807) 500000))⟩,
    ⟨17, 13, true, ((mkRat (254881) 500000))⟩,
    ⟨18, 5, false, ((mkRat (128487) 200000))⟩,
    ⟨19, 4, false, ((mkRat (10001) 31250))⟩,
    ⟨20, 11, true, ((mkRat (692649) 1000000))⟩,
    ⟨21, 8, true, ((mkRat (86759) 100000))⟩,
    ⟨2, 3, false, ((mkRat (66733) 250000))⟩,
    ⟨2, 10, true, ((mkRat (47401) 62500))⟩,
    ⟨22, 1, false, ((mkRat (914913) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (7598) 15625))⟩,
    ⟨23, 0, false, ((mkRat (491047) 500000))⟩,
    ⟨24, 1, true, ((mkRat (358273) 1000000))⟩,
    ⟨7, 13, false, ((mkRat (428129) 500000))⟩,
    ⟨8, 12, false, ((mkRat (3189) 4000))⟩,
    ⟨25, 7, false, ((mkRat (513461) 1000000))⟩,
    ⟨26, 4, true, ((mkRat (63899) 500000))⟩,
    ⟨9, 5, true, ((mkRat (15039) 40000))⟩,
    ⟨10, 7, true, ((mkRat (121929) 500000))⟩,
    ⟨11, 6, true, ((mkRat (31063) 100000))⟩,
    ⟨12, 6, false, ((mkRat (151189) 250000))⟩,
    ⟨13, 12, true, ((mkRat (76047) 200000))⟩,
    ⟨27, 12, false, ((mkRat (387573) 500000))⟩,
    ⟨17, 13, true, ((mkRat (128631) 250000))⟩,
    ⟨28, 8, true, ((mkRat (889627) 1000000))⟩,
    ⟨18, 5, false, ((mkRat (309993) 500000))⟩,
    ⟨19, 4, false, ((mkRat (305271) 1000000))⟩,
    ⟨29, 2, true, ((mkRat (101649) 1000000))⟩,
    ⟨20, 11, true, ((mkRat (70473) 100000))⟩,
    ⟨2, 3, false, ((mkRat (65589) 250000))⟩,
    ⟨2, 10, true, ((mkRat (759539) 1000000))⟩,
    ⟨30, 3, true, ((mkRat (18939) 200000))⟩,
    ⟨22, 1, false, ((mkRat (447957) 500000))⟩,
    ⟨3, 9, true, ((mkRat (244203) 500000))⟩,
    ⟨3, 10, false, ((mkRat (878833) 1000000))⟩,
    ⟨23, 0, false, ((mkRat (487401) 500000))⟩,
    ⟨24, 1, true, ((mkRat (363339) 1000000))⟩,
    ⟨7, 13, false, ((mkRat (856011) 1000000))⟩,
    ⟨25, 7, false, ((mkRat (484443) 1000000))⟩,
    ⟨26, 4, true, ((mkRat (64301) 500000))⟩,
    ⟨9, 5, true, ((mkRat (1177) 3125))⟩,
    ⟨10, 7, true, ((mkRat (244713) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (2489) 8000))⟩,
    ⟨12, 6, false, ((mkRat (594793) 1000000))⟩,
    ⟨13, 12, true, ((mkRat (7631) 20000))⟩,
    ⟨27, 12, false, ((mkRat (771163) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (16119) 31250))⟩,
    ⟨31, 2, false, ((mkRat (401303) 1000000))⟩,
    ⟨28, 8, true, ((mkRat (894369) 1000000))⟩,
    ⟨32, 9, false, ((mkRat (867241) 1000000))⟩,
    ⟨18, 5, false, ((mkRat (308029) 500000))⟩,
    ⟨19, 4, false, ((mkRat (303069) 1000000))⟩],
    [((mkRat (703629) 1000000), (mkRat (487401) 500000)), ((mkRat (363339) 1000000), (mkRat (447957) 500000)), ((mkRat (101649) 1000000), (mkRat (401303) 1000000)), ((mkRat (18939) 200000), (mkRat (65589) 250000)), ((mkRat (64301) 500000), (mkRat (303069) 1000000)), ((mkRat (1177) 3125), (mkRat (308029) 500000)), ((mkRat (2489) 8000), (mkRat (594793) 1000000)), ((mkRat (244713) 1000000), (mkRat (484443) 1000000)), ((mkRat (894369) 1000000), 1), ((mkRat (244203) 500000), (mkRat (867241) 1000000)), ((mkRat (759539) 1000000), (mkRat (878833) 1000000)), ((mkRat (70473) 100000), 1), ((mkRat (7631) 20000), (mkRat (771163) 1000000)), ((mkRat (16119) 31250), (mkRat (856011) 1000000))]⟩⟩

def bittt_node_rmpppmmmmmpppStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-206337974611) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-46007118073) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-39242594521) 250000000000)),
    .box (1, 2, 9) true ((mkRat (4910430927) 125000000000)),
    .box (1, 5, 7) true ((mkRat (-1636671039) 125000000000)),
    .box (1, 5, 8) true ((mkRat (-66655180571) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (23510007599) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-13604005959) 200000000000)),
    .box (1, 6, 8) true ((mkRat (-166822863879) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (2684685681) 31250000000)),
    .box (2, 5, 7) false ((mkRat (-11472168441) 50000000000)),
    .box (2, 5, 8) false ((mkRat (-1916988451) 10000000000)),
    .box (2, 5, 9) false ((mkRat (1385482919) 125000000000)),
    .box (2, 6, 7) false ((mkRat (8847056753) 125000000000)),
    .box (2, 7, 9) true ((mkRat (4985760709) 62500000000)),
    .box (3, 4, 5) true ((mkRat (-40097905259) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-79913740241) 500000000000)),
    .box (3, 5, 9) false ((mkRat (10602629119) 200000000000)),
    .box (3, 6, 8) false ((mkRat (-102958816849) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (68918823387) 1000000000000)),
    .box (4, 5, 6) true ((mkRat (37142803139) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-195728073) 976562500)),
    .box (4, 5, 9) true ((mkRat (-4621329301) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-155765951663) 1000000000000)),
    .box (5, 6, 7) true ((mkRat (74230865697) 1000000000000)),
    .box (5, 6, 8) true ((mkRat (14856498363) 250000000000)),
    .box (5, 6, 9) true ((mkRat (24670400037) 500000000000)),
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .capacity ⟨(0, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (138312002897) 250000000000)),
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (32544544481) 125000000000)),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .mesh (0, 4, 7, 9, 5, 6) true],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (703629) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (427650003) 3125000000))),
    (.floor (0, 2, 7) true, ((mkRat (88728473817) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (223678937533) 250000000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (352051680601) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (487401) 500000))),
    (.cap (0, 1, 4) false .box, ((mkRat (31968144189) 125000000000))),
    (.cap (0, 1, 6) false .box, ((mkRat (289902702993) 500000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (487401) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (428344083033) 500000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (198074869589) 200000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (301492867651) 500000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (114323980493) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (95375039383) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (16241971853) 20000000000))),
    (.cap (0, 5, 7) false .box, ((mkRat (138312002897) 250000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (766427446839) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (186117160783) 250000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (486420764649) 1000000000000)))], #[⟨.relation (.fan (0, 4, 7) 9), [55, 44, 22], ⟨areaIndex (0, 4, 9), false, ((mkRat (581751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [10, 3, 1, 16, 55], ⟨areaIndex (0, 1, 5), true, ((mkRat (94877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [7, 18, 8, 11, 55], ⟨areaIndex (0, 3, 6), true, ((mkRat (7153) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [26, 62, 31, 0, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (128079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [39, 0, 64, 63, 53], ⟨areaIndex (1, 3, 6), true, ((mkRat (4151) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [35, 7, 37, 4, 59], ⟨areaIndex (0, 3, 7), true, ((mkRat (73311) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 30, 7, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (78949) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [43, 14, 44, 13, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (94877) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 31, 7, 65, 10, 54], ⟨areaIndex (1, 3, 5), true, ((mkRat (45577) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 5), [67, 16, 27, 66, 69, 12, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (106549) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [69, 18, 39, 3, 31, 66, 57], ⟨areaIndex (1, 3, 6), true, ((mkRat (10747) 62500))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [34, 18, 39, 6, 36, 66, 57], ⟨areaIndex (2, 3, 6), true, ((mkRat (1584) 15625))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [70, 18, 41, 66, 39, 12, 57], ⟨areaIndex (3, 4, 6), true, ((mkRat (198813) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [37, 23, 44, 9, 38, 21, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (104217) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [37, 2, 12, 71, 66, 28, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (235257) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [67, 5, 7, 24, 1, 34, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (134143) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 44, 66, 30, 3, 38, 61], ⟨areaIndex (1, 3, 7), true, ((mkRat (246867) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [67, 15, 7, 31, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (6831) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [37, 15, 12, 39, 66, 78, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (119663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 62, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (280877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [32, 62, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (280877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [76, 5, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (363991) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [37, 7, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (43993) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [78, 10, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (4614) 15625))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [15, 18, 79], ⟨areaIndex (0, 5, 7), true, ((mkRat (305663) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [72, 36, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (17961) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 74, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (290217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [47, 71, 63, 80, 14, 30, 38], ⟨areaIndex (4, 6, 9), true, ((mkRat (125809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [49, 31, 15, 62, 7, 67, 73], ⟨areaIndex (3, 4, 5), true, ((mkRat (282777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [49, 31, 15, 62, 14, 30, 88], ⟨areaIndex (4, 5, 9), true, ((mkRat (64101) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [50, 75, 18, 80, 0, 83], ⟨areaIndex (0, 3, 6), true, ((mkRat (130509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [51, 33, 23, 81, 83, 77, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (61743) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [53, 39, 15, 91, 12, 87, 42], ⟨areaIndex (4, 6, 7), true, ((mkRat (45579) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [53, 39, 15, 91, 22, 92, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (126389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [55, 42, 85, 10, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (24369) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [55, 93, 18, 84, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (532007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [55, 93, 18, 84, 7, 83], ⟨areaIndex (0, 3, 6), true, ((mkRat (38837) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 93, 18, 84, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (496119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [56, 68, 23, 14, 83, 87, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (65209) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [57, 79, 18, 15, 4, 86, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (62837) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [60, 39, 36, 100, 82, 7, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (298093) 1000000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [10], ⟨areaIndex (0, 4, 7), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [24, 5, 95], ⟨areaIndex (0, 1, 2), true, ((mkRat (81831) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 97, 15], ⟨areaIndex (0, 3, 5), true, ((mkRat (85337) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [90, 10, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (157101) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 20, 94], ⟨areaIndex (0, 7, 9), true, ((mkRat (312389) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [100, 36, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (155837) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 99, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (158209) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [44, 90, 45], ⟨areaIndex (4, 5, 7), true, ((mkRat (157101) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [104, 1, 10, 0, 52], ⟨areaIndex (0, 1, 5), true, ((mkRat (98127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [7, 18, 83, 101, 55], ⟨areaIndex (0, 3, 6), true, ((mkRat (155993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [108, 0, 67, 83, 52], ⟨areaIndex (1, 3, 7), true, ((mkRat (129937) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [43, 105, 44, 13, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (98309) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 31, 7, 71, 10, 98], ⟨areaIndex (1, 3, 5), true, ((mkRat (43477) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [114, 18, 39, 3, 31, 83, 57], ⟨areaIndex (1, 3, 6), true, ((mkRat (190177) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [89, 18, 78, 83, 39, 102, 57], ⟨areaIndex (3, 4, 6), true, ((mkRat (57351) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [104, 25, 39, 103, 111, 24, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (50033) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [108, 110, 102, 114, 83, 27, 52], ⟨areaIndex (1, 5, 7), true, ((mkRat (46549) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [67, 5, 7, 24, 1, 107, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (6863) 50000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [67, 117, 7, 31, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (2761) 25000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [108, 117, 102, 39, 83, 120, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (133821) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [119, 5, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (91777) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [108, 7, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (257383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 111, 117], ⟨areaIndex (0, 3, 5), true, ((mkRat (349059) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [120, 10, 117], ⟨areaIndex (0, 4, 6), true, ((mkRat (151753) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [109, 55, 10], ⟨areaIndex (0, 5, 7), false, ((mkRat (546549) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [44, 55, 106], ⟨areaIndex (0, 4, 9), false, ((mkRat (274181) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [117, 18, 121], ⟨areaIndex (0, 5, 7), true, ((mkRat (326887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 114, 124, 110, 105, 30, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (17791) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [96, 31, 117, 110, 7, 67, 116], ⟨areaIndex (3, 4, 5), true, ((mkRat (299889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 130, 10, 124, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (298743) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [131, 39, 117, 111, 3, 112, 118], ⟨areaIndex (1, 6, 7), true, ((mkRat (309083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [131, 39, 117, 111, 102, 108, 109], ⟨areaIndex (4, 6, 7), true, ((mkRat (196917) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [131, 39, 117, 111, 106, 99, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (26683) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [55, 109, 128, 10, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (49773) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [55, 109, 128, 10, 122, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (229) 1600))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [55, 109, 128, 10, 52, 108], ⟨areaIndex (3, 4, 5), false, ((mkRat (52351) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [55, 133, 18, 125, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (502161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [55, 133, 18, 125, 7, 123], ⟨areaIndex (0, 3, 6), true, ((mkRat (42287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 133, 18, 125, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (466917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [56, 113, 23, 105, 123, 108, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (34621) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [126, 121, 18, 117, 4, 107, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (130209) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [24, 136, 135], ⟨areaIndex (0, 1, 2), true, ((mkRat (335671) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [31, 135, 117], ⟨areaIndex (0, 1, 6), true, ((mkRat (73153) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [132, 144, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (138939) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 139, 117], ⟨areaIndex (0, 3, 5), true, ((mkRat (181107) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [129, 10, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (41041) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 20, 134], ⟨areaIndex (0, 7, 9), true, ((mkRat (63883) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [142, 36, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (316209) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 141, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (81121) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [44, 129, 45], ⟨areaIndex (4, 5, 7), true, ((mkRat (41041) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 30, 7, 127], ⟨areaIndex (1, 3, 4), true, ((mkRat (20939) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [43, 147, 44, 13, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (49843) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [114, 10, 27, 146, 137], ⟨areaIndex (0, 1, 5), true, ((mkRat (25741) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [149, 10, 119, 146, 137], ⟨areaIndex (0, 2, 5), true, ((mkRat (151143) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 31, 7, 115, 10, 140], ⟨areaIndex (1, 3, 5), true, ((mkRat (234611) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [156, 18, 39, 145, 31, 123, 126], ⟨areaIndex (1, 3, 6), true, ((mkRat (8077) 40000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [130, 18, 120, 123, 39, 102, 126], ⟨areaIndex (3, 4, 6), true, ((mkRat (243149) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [146, 25, 39, 143, 139, 24, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (105207) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [150, 154, 102, 156, 123, 27, 52], ⟨areaIndex (1, 5, 7), true, ((mkRat (50593) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [152, 155, 7, 24, 1, 149, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (141499) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 44, 123, 30, 145, 38, 127], ⟨areaIndex (1, 3, 7), true, ((mkRat (280801) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [152, 159, 7, 31, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (112311) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [150, 159, 102, 39, 123, 163, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (7049) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 154, 159], ⟨areaIndex (0, 1, 6), true, ((mkRat (301171) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [132, 165, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (351627) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [161, 155, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (192821) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [150, 7, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (265449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 139, 159], ⟨areaIndex (0, 3, 5), true, ((mkRat (73471) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [163, 10, 159], ⟨areaIndex (0, 4, 6), true, ((mkRat (155259) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [151, 55, 10], ⟨areaIndex (0, 5, 7), false, ((mkRat (532423) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [44, 55, 148], ⟨areaIndex (0, 4, 9), false, ((mkRat (67667) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [159, 18, 164], ⟨areaIndex (0, 5, 7), true, ((mkRat (339187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 156, 169, 154, 147, 30, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (149637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [138, 31, 159, 154, 7, 152, 158], ⟨areaIndex (3, 4, 5), true, ((mkRat (158849) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 175, 10, 169, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (579677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [176, 39, 159, 139, 166, 162, 160], ⟨areaIndex (1, 6, 7), true, ((mkRat (165129) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [176, 39, 159, 139, 102, 150, 151], ⟨areaIndex (4, 6, 7), true, ((mkRat (101413) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [176, 39, 159, 139, 148, 141, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (137579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [55, 151, 173, 10, 167, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (154451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [55, 151, 173, 10, 52, 150], ⟨areaIndex (3, 4, 5), false, ((mkRat (7968) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [55, 178, 18, 170, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (245041) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [55, 178, 18, 170, 7, 168], ⟨areaIndex (0, 3, 6), true, ((mkRat (173667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 178, 18, 170, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (455099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [56, 153, 23, 147, 168, 150, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (140677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [171, 164, 18, 159, 4, 149, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (32997) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [24, 180, 154], ⟨areaIndex (0, 1, 2), true, ((mkRat (70083) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [156, 169, 154], ⟨areaIndex (0, 1, 3), true, ((mkRat (70493) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [177, 165, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (724429) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [161, 180, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (7779) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 183, 159], ⟨areaIndex (0, 3, 5), true, ((mkRat (185937) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [174, 10, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (335637) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 20, 179], ⟨areaIndex (0, 7, 9), true, ((mkRat (323579) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [186, 36, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (79497) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 185, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (326677) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [44, 174, 45], ⟨areaIndex (4, 5, 7), true, ((mkRat (335637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 102, 190, 168, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (45393) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 30, 7, 172], ⟨areaIndex (1, 3, 4), true, ((mkRat (84843) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [43, 192, 44, 13, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (100399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [156, 10, 27, 191, 181], ⟨areaIndex (0, 1, 5), true, ((mkRat (27651) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [194, 10, 161, 191, 181], ⟨areaIndex (0, 2, 5), true, ((mkRat (161177) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 31, 7, 157, 10, 184], ⟨areaIndex (1, 3, 5), true, ((mkRat (7597) 31250))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [31, 102, 164, 1, 177, 10, 184], ⟨areaIndex (1, 5, 7), true, ((mkRat (52913) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [202, 18, 39, 189, 31, 168, 171], ⟨areaIndex (1, 3, 6), true, ((mkRat (26921) 125000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [194, 18, 39, 197, 36, 168, 171], ⟨areaIndex (2, 3, 6), true, ((mkRat (66813) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [175, 18, 163, 168, 39, 102, 171], ⟨areaIndex (3, 4, 6), true, ((mkRat (255317) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [191, 25, 39, 187, 183, 24, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (108717) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [198, 201, 7, 24, 1, 194, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (143753) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [188, 44, 168, 30, 189, 38, 172], ⟨areaIndex (1, 3, 7), true, ((mkRat (291163) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [198, 207, 7, 31, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (28289) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [195, 207, 102, 39, 168, 210, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (17939) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 200, 207], ⟨areaIndex (0, 1, 6), true, ((mkRat (312321) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [177, 212, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (735579) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [208, 201, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (39793) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [195, 7, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (133821) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 183, 207], ⟨areaIndex (0, 3, 5), true, ((mkRat (46923) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [210, 10, 207], ⟨areaIndex (0, 4, 6), true, ((mkRat (314873) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [44, 55, 193], ⟨areaIndex (0, 4, 9), false, ((mkRat (134293) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [207, 18, 211], ⟨areaIndex (0, 5, 7), true, ((mkRat (345229) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [205, 36, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (159813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 202, 216, 200, 192, 30, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (15351) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [182, 31, 207, 200, 7, 198, 206], ⟨areaIndex (3, 4, 5), true, ((mkRat (81649) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 222, 10, 216, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (570779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [52, 222, 10, 216, 215, 55], ⟨areaIndex (0, 5, 7), false, ((mkRat (524539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [223, 39, 207, 183, 213, 209, 203], ⟨areaIndex (1, 6, 7), true, ((mkRat (2771) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [223, 39, 207, 183, 102, 195, 196], ⟨areaIndex (4, 6, 7), true, ((mkRat (20517) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [223, 39, 207, 183, 193, 185, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (2793) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [55, 196, 219, 10, 214, 197], ⟨areaIndex (0, 2, 5), true, ((mkRat (161743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [55, 196, 219, 10, 52, 195], ⟨areaIndex (3, 4, 5), false, ((mkRat (62933) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [55, 226, 18, 217, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (48529) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [55, 226, 18, 217, 7, 215], ⟨areaIndex (0, 3, 6), true, ((mkRat (175603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 226, 18, 217, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (450411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [56, 199, 23, 192, 215, 195, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (141351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [24, 228, 200], ⟨areaIndex (0, 1, 2), true, ((mkRat (365347) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [202, 216, 200], ⟨areaIndex (0, 1, 3), true, ((mkRat (182273) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [225, 212, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (46981) 62500))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [208, 228, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (12453) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 231, 207], ⟨areaIndex (0, 3, 5), true, ((mkRat (9433) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [221, 10, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (33951) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 20, 227], ⟨areaIndex (0, 7, 9), true, ((mkRat (6513) 20000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 233, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (327351) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [44, 221, 45], ⟨areaIndex (4, 5, 7), true, ((mkRat (33951) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 102, 237, 215, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (185013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 30, 7, 218], ⟨areaIndex (1, 3, 4), true, ((mkRat (85501) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [43, 239, 44, 13, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (100777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [202, 10, 27, 238, 229], ⟨areaIndex (0, 1, 5), true, ((mkRat (28651) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [220, 10, 208, 238, 229], ⟨areaIndex (0, 2, 5), true, ((mkRat (20847) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 31, 7, 204, 10, 232], ⟨areaIndex (1, 3, 5), true, ((mkRat (24841) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [31, 102, 211, 1, 225, 10, 232], ⟨areaIndex (1, 5, 7), true, ((mkRat (271169) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [248, 18, 39, 236, 31, 215, 224], ⟨areaIndex (1, 3, 6), true, ((mkRat (224769) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [220, 18, 39, 243, 36, 215, 224], ⟨areaIndex (2, 3, 6), true, ((mkRat (34231) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [222, 18, 210, 215, 39, 102, 224], ⟨areaIndex (3, 4, 6), true, ((mkRat (261633) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [238, 25, 39, 234, 231, 24, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (1741) 15625))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [244, 247, 7, 24, 1, 220, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (145109) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [235, 44, 215, 30, 236, 38, 218], ⟨areaIndex (1, 3, 7), true, ((mkRat (302703) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [244, 253, 7, 31, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (56889) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [241, 253, 102, 39, 215, 256, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (144899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [24, 247, 246], ⟨areaIndex (0, 1, 2), true, ((mkRat (18719) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 246, 253], ⟨areaIndex (0, 1, 6), true, ((mkRat (79757) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [225, 259, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (758403) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [254, 247, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (80977) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [241, 7, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (67079) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 231, 253], ⟨areaIndex (0, 3, 5), true, ((mkRat (380027) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [256, 10, 253], ⟨areaIndex (0, 4, 6), true, ((mkRat (159101) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [44, 55, 240], ⟨areaIndex (0, 4, 9), false, ((mkRat (535101) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [253, 18, 257], ⟨areaIndex (0, 5, 7), true, ((mkRat (349323) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [251, 25, 250], ⟨areaIndex (1, 2, 3), true, ((mkRat (454693) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [251, 36, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (80731) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 248, 263, 246, 239, 30, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (77909) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [230, 31, 253, 246, 7, 244, 252], ⟨areaIndex (3, 4, 5), true, ((mkRat (41387) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 270, 10, 263, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (566279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [52, 270, 10, 263, 262, 55], ⟨areaIndex (0, 5, 7), false, ((mkRat (260071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [271, 39, 253, 231, 260, 255, 249], ⟨areaIndex (1, 6, 7), true, ((mkRat (22337) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [271, 39, 253, 231, 102, 241, 242], ⟨areaIndex (4, 6, 7), true, ((mkRat (412591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [271, 39, 253, 231, 240, 233, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (140721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 3, false⟩, [55, 242, 266, 10, 47, 244, 255], ⟨areaIndex (1, 3, 5), false, ((mkRat (53821) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [55, 242, 266, 10, 52, 241], ⟨areaIndex (3, 4, 5), false, ((mkRat (499147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [55, 274, 18, 264, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (48299) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [55, 274, 18, 264, 7, 262], ⟨areaIndex (0, 3, 6), true, ((mkRat (88381) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 274, 18, 264, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (2801) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [56, 245, 23, 239, 262, 241, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (141593) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [248, 263, 246], ⟨areaIndex (0, 1, 3), true, ((mkRat (743041) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [273, 259, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (38471) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 279, 253], ⟨areaIndex (0, 3, 5), true, ((mkRat (190593) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [274, 264, 18], ⟨areaIndex (0, 4, 7), true, ((mkRat (823793) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [269, 10, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (170909) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 20, 275], ⟨areaIndex (0, 7, 9), true, ((mkRat (326721) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 281, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (327593) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [44, 269, 45], ⟨areaIndex (4, 5, 7), true, ((mkRat (170909) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 285, 261, 262, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (3741) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 5⟩), [267, 27, 24, 244, 276], ⟨areaIndex (1, 2, 4), true, ((mkRat (67573) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 30, 7, 265], ⟨areaIndex (1, 3, 4), true, ((mkRat (171663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [43, 286, 44, 13, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (50501) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [248, 10, 27, 284, 277], ⟨areaIndex (0, 1, 5), true, ((mkRat (14663) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [268, 10, 254, 284, 277], ⟨areaIndex (0, 2, 5), true, ((mkRat (85491) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [291, 284, 27, 4, 24, 7, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (147079) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 31, 7, 250, 10, 280], ⟨areaIndex (1, 3, 5), true, ((mkRat (31451) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [31, 285, 257, 1, 273, 10, 280], ⟨areaIndex (1, 5, 7), true, ((mkRat (137591) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [297, 18, 39, 283, 31, 262, 272], ⟨areaIndex (1, 3, 6), true, ((mkRat (230531) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [268, 18, 39, 290, 36, 262, 272], ⟨areaIndex (2, 3, 6), true, ((mkRat (34789) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [270, 18, 256, 262, 39, 285, 272], ⟨areaIndex (3, 4, 6), true, ((mkRat (265183) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [284, 25, 39, 258, 279, 24, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (11313) 100000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [282, 44, 262, 30, 283, 38, 265], ⟨areaIndex (1, 3, 7), true, ((mkRat (309497) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [292, 302, 7, 31, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (57077) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [288, 302, 285, 39, 262, 304, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (29141) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [24, 295, 294], ⟨areaIndex (0, 1, 2), true, ((mkRat (190643) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 294, 302], ⟨areaIndex (0, 1, 6), true, ((mkRat (161717) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [273, 307, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (386913) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [296, 295, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (411061) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [288, 7, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (134279) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 279, 302], ⟨areaIndex (0, 3, 5), true, ((mkRat (95723) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [304, 10, 302], ⟨areaIndex (0, 4, 6), true, ((mkRat (80071) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [274, 312, 18], ⟨areaIndex (0, 4, 7), true, ((mkRat (6607) 8000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [44, 55, 287], ⟨areaIndex (0, 4, 9), false, ((mkRat (53403) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [302, 18, 305], ⟨areaIndex (0, 5, 7), true, ((mkRat (70367) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [300, 25, 299], ⟨areaIndex (1, 2, 3), true, ((mkRat (462687) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [300, 36, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (81289) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 297, 311, 294, 286, 30, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (78611) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [278, 31, 302, 294, 7, 292, 301], ⟨areaIndex (3, 4, 5), true, ((mkRat (417) 1250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 319, 10, 311, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (22551) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [52, 319, 10, 311, 310, 55], ⟨areaIndex (0, 5, 7), false, ((mkRat (129427) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [320, 39, 302, 279, 308, 303, 298], ⟨areaIndex (1, 6, 7), true, ((mkRat (364323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [320, 39, 302, 279, 313, 288, 289], ⟨areaIndex (4, 6, 7), true, ((mkRat (414249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [320, 39, 302, 279, 287, 281, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (28261) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 3, false⟩, [55, 289, 315, 10, 47, 292, 303], ⟨areaIndex (1, 3, 5), false, ((mkRat (106661) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [55, 289, 315, 10, 52, 288], ⟨areaIndex (3, 4, 5), false, ((mkRat (99303) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [55, 323, 18, 312, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (96259) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [55, 323, 18, 312, 7, 310], ⟨areaIndex (0, 3, 6), true, ((mkRat (177429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 323, 18, 312, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (223251) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [56, 293, 23, 286, 310, 288, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (141699) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [297, 311, 294], ⟨areaIndex (0, 1, 3), true, ((mkRat (187951) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [322, 307, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (780757) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 328, 302], ⟨areaIndex (0, 3, 5), true, ((mkRat (383559) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [323, 312, 18], ⟨areaIndex (0, 4, 7), true, ((mkRat (827533) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [318, 10, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (171611) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 20, 324], ⟨areaIndex (0, 7, 9), true, ((mkRat (65461) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 330, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (327699) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [44, 318, 45], ⟨areaIndex (4, 5, 7), true, ((mkRat (171611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 334, 309, 310, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (7567) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 5⟩), [316, 27, 24, 292, 325], ⟨areaIndex (1, 2, 4), true, ((mkRat (5531) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 30, 7, 314], ⟨areaIndex (1, 3, 4), true, ((mkRat (21501) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [43, 335, 44, 13, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (101139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [297, 10, 27, 333, 326], ⟨areaIndex (0, 1, 5), true, ((mkRat (11897) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [317, 10, 296, 333, 326], ⟨areaIndex (0, 2, 5), true, ((mkRat (87261) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [340, 333, 27, 4, 24, 7, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (148639) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 31, 7, 299, 10, 329], ⟨areaIndex (1, 3, 5), true, ((mkRat (253743) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [31, 334, 305, 1, 322, 10, 329], ⟨areaIndex (1, 5, 7), true, ((mkRat (139297) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [346, 18, 39, 332, 31, 310, 321], ⟨areaIndex (1, 3, 6), true, ((mkRat (117039) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [317, 18, 39, 339, 36, 310, 321], ⟨areaIndex (2, 3, 6), true, ((mkRat (35159) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [319, 18, 304, 310, 39, 334, 321], ⟨areaIndex (3, 4, 6), true, ((mkRat (1339) 5000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [333, 25, 39, 306, 328, 24, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (114337) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [331, 44, 310, 30, 332, 38, 314], ⟨areaIndex (1, 3, 7), true, ((mkRat (15683) 50000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [341, 351, 7, 31, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (114407) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [337, 351, 334, 39, 310, 353, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (36641) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [24, 344, 343], ⟨areaIndex (0, 1, 2), true, ((mkRat (96623) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 343, 351], ⟨areaIndex (0, 1, 6), true, ((mkRat (326307) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [322, 356, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (78363) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [345, 344, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (416161) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [337, 7, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (33583) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 328, 351], ⟨areaIndex (0, 3, 5), true, ((mkRat (192383) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [353, 10, 351], ⟨areaIndex (0, 4, 6), true, ((mkRat (20109) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [323, 361, 18], ⟨areaIndex (0, 4, 7), true, ((mkRat (828993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [44, 55, 336], ⟨areaIndex (0, 4, 9), false, ((mkRat (266723) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [351, 18, 354], ⟨areaIndex (0, 5, 7), true, ((mkRat (353901) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [349, 25, 348], ⟨areaIndex (1, 2, 3), true, ((mkRat (233857) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [349, 36, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (81659) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 346, 360, 343, 335, 30, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (158133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [327, 31, 351, 343, 7, 341, 350], ⟨areaIndex (3, 4, 5), true, ((mkRat (167667) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 368, 10, 360, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (562041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [52, 368, 10, 360, 359, 55], ⟨areaIndex (0, 5, 7), false, ((mkRat (129007) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [369, 39, 351, 328, 357, 352, 347], ⟨areaIndex (1, 6, 7), true, ((mkRat (73859) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [369, 39, 351, 328, 362, 337, 338], ⟨areaIndex (4, 6, 7), true, ((mkRat (415547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [369, 39, 351, 328, 336, 330, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (35419) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 3, false⟩, [55, 338, 364, 10, 47, 341, 352], ⟨areaIndex (1, 3, 5), false, ((mkRat (423627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [55, 338, 364, 10, 52, 337], ⟨areaIndex (3, 4, 5), false, ((mkRat (494359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [55, 372, 18, 361, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (14999) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [55, 372, 18, 361, 7, 359], ⟨areaIndex (0, 3, 6), true, ((mkRat (44469) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 372, 18, 361, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (111301) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [56, 342, 23, 335, 359, 337, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (70877) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [346, 360, 343], ⟨areaIndex (0, 1, 3), true, ((mkRat (757479) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [371, 356, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (394301) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 377, 351], ⟨areaIndex (0, 3, 5), true, ((mkRat (385213) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [372, 361, 18], ⟨areaIndex (0, 4, 7), true, ((mkRat (830291) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [367, 10, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (344133) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 20, 373], ⟨areaIndex (0, 7, 9), true, ((mkRat (81919) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 379, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (163877) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [44, 367, 45], ⟨areaIndex (4, 5, 7), true, ((mkRat (344133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 383, 358, 359, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (190861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 5⟩), [365, 27, 24, 341, 374], ⟨areaIndex (1, 2, 4), true, ((mkRat (140439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 30, 7, 363], ⟨areaIndex (1, 3, 4), true, ((mkRat (43049) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [43, 384, 44, 13, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (25307) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [346, 10, 27, 382, 375], ⟨areaIndex (0, 1, 5), true, ((mkRat (120201) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [366, 10, 345, 382, 375], ⟨areaIndex (0, 2, 5), true, ((mkRat (177269) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [389, 382, 27, 4, 24, 7, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (149729) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 31, 7, 348, 10, 378], ⟨areaIndex (1, 3, 5), true, ((mkRat (31903) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [31, 383, 354, 1, 371, 10, 378], ⟨areaIndex (1, 5, 7), true, ((mkRat (281201) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [395, 18, 39, 381, 31, 359, 370], ⟨areaIndex (1, 3, 6), true, ((mkRat (11827) 50000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [366, 18, 39, 388, 36, 359, 370], ⟨areaIndex (2, 3, 6), true, ((mkRat (35421) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [368, 18, 353, 359, 39, 383, 370], ⟨areaIndex (3, 4, 6), true, ((mkRat (67409) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [382, 25, 39, 355, 377, 24, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (14403) 125000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [380, 44, 359, 30, 381, 38, 363], ⟨areaIndex (1, 3, 7), true, ((mkRat (316379) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [390, 400, 7, 31, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (57293) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [386, 400, 383, 39, 359, 402, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (9199) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [24, 393, 392], ⟨areaIndex (0, 1, 2), true, ((mkRat (39047) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 392, 400], ⟨areaIndex (0, 1, 6), true, ((mkRat (13137) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [371, 405, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (2471) 3125))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [394, 393, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (209999) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [386, 7, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (268719) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 377, 400], ⟨areaIndex (0, 3, 5), true, ((mkRat (3861) 10000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [402, 10, 400], ⟨areaIndex (0, 4, 6), true, ((mkRat (32281) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [372, 410, 18], ⟨areaIndex (0, 4, 7), true, ((mkRat (831357) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [44, 55, 385], ⟨areaIndex (0, 4, 9), false, ((mkRat (21323) 40000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [400, 18, 403], ⟨areaIndex (0, 5, 7), true, ((mkRat (22213) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [398, 25, 397], ⟨areaIndex (1, 2, 3), true, ((mkRat (58903) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [398, 36, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (81921) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 395, 409, 392, 384, 30, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (158751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [376, 31, 400, 392, 7, 390, 399], ⟨areaIndex (3, 4, 5), true, ((mkRat (67319) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 417, 10, 409, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (28039) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [52, 417, 10, 409, 408, 55], ⟨areaIndex (0, 5, 7), false, ((mkRat (514809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [418, 39, 400, 377, 406, 401, 396], ⟨areaIndex (1, 6, 7), true, ((mkRat (372927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [418, 39, 400, 377, 411, 386, 387], ⟨areaIndex (4, 6, 7), true, ((mkRat (416467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [418, 39, 400, 377, 385, 379, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (8871) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 3, false⟩, [55, 387, 413, 10, 47, 390, 401], ⟨areaIndex (1, 3, 5), false, ((mkRat (421479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [55, 387, 413, 10, 52, 386], ⟨areaIndex (3, 4, 5), false, ((mkRat (492789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [55, 421, 18, 410, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (119757) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [55, 421, 18, 410, 7, 408], ⟨areaIndex (0, 3, 6), true, ((mkRat (35639) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 421, 18, 410, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (111071) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [56, 391, 23, 384, 408, 386, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (70893) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [395, 409, 392], ⟨areaIndex (0, 1, 3), true, ((mkRat (30461) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [420, 405, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (49647) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 426, 400], ⟨areaIndex (0, 3, 5), true, ((mkRat (386419) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [421, 410, 18], ⟨areaIndex (0, 4, 7), true, ((mkRat (832277) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [416, 10, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (344751) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 20, 422], ⟨areaIndex (0, 7, 9), true, ((mkRat (5124) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 428, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (163893) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [44, 416, 45], ⟨areaIndex (4, 5, 7), true, ((mkRat (344751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 432, 407, 408, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (12007) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 5⟩), [414, 27, 24, 390, 423], ⟨areaIndex (1, 2, 4), true, ((mkRat (141971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 30, 7, 412], ⟨areaIndex (1, 3, 4), true, ((mkRat (43079) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [43, 433, 44, 13, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (12661) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [395, 10, 27, 431, 424], ⟨areaIndex (0, 1, 5), true, ((mkRat (121091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [415, 10, 394, 431, 424], ⟨areaIndex (0, 2, 5), true, ((mkRat (717) 4000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [438, 431, 27, 4, 24, 7, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (15051) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 31, 7, 397, 10, 427], ⟨areaIndex (1, 3, 5), true, ((mkRat (64067) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [31, 432, 403, 1, 420, 10, 427], ⟨areaIndex (1, 5, 7), true, ((mkRat (283089) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [444, 18, 39, 430, 31, 408, 419], ⟨areaIndex (1, 3, 6), true, ((mkRat (238337) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [415, 18, 39, 437, 36, 408, 419], ⟨areaIndex (2, 3, 6), true, ((mkRat (35611) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [417, 18, 402, 408, 39, 432, 419], ⟨areaIndex (3, 4, 6), true, ((mkRat (270967) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [431, 25, 39, 404, 426, 24, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (28973) 250000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [429, 44, 408, 30, 430, 38, 412], ⟨areaIndex (1, 3, 7), true, ((mkRat (159159) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [439, 449, 7, 31, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (57359) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [435, 449, 432, 39, 408, 451, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (147637) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 46, 435, 23, 408, 440, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (147743) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [24, 442, 441], ⟨areaIndex (0, 1, 2), true, ((mkRat (393341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 441, 449], ⟨areaIndex (0, 1, 6), true, ((mkRat (329983) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [420, 455, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (79591) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [443, 442, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (10569) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [435, 7, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (268751) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 426, 449], ⟨areaIndex (0, 3, 5), true, ((mkRat (387087) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [451, 10, 449], ⟨areaIndex (0, 4, 6), true, ((mkRat (32361) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [421, 460, 18], ⟨areaIndex (0, 4, 7), true, ((mkRat (833077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [44, 55, 434], ⟨areaIndex (0, 4, 9), false, ((mkRat (106563) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [449, 18, 452], ⟨areaIndex (0, 5, 7), true, ((mkRat (356529) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [447, 25, 446], ⟨areaIndex (1, 2, 3), true, ((mkRat (473781) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [447, 36, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (82111) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 453, 440], ⟨areaIndex (3, 4, 8), true, ((mkRat (342031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 444, 459, 441, 13, 29, 466], ⟨areaIndex (4, 5, 8), true, ((mkRat (281933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 444, 459, 441, 433, 30, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (159183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [425, 31, 449, 441, 7, 439, 448], ⟨areaIndex (3, 4, 5), true, ((mkRat (168751) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 469, 10, 459, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (559873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [52, 469, 10, 459, 458, 55], ⟨areaIndex (0, 5, 7), false, ((mkRat (128483) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [470, 39, 449, 426, 456, 450, 445], ⟨areaIndex (1, 6, 7), true, ((mkRat (75113) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [470, 39, 449, 426, 461, 435, 436], ⟨areaIndex (4, 6, 7), true, ((mkRat (417119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 8, true⟩, [470, 39, 449, 426, 13, 466, 467], ⟨areaIndex (4, 6, 8), true, ((mkRat (362821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [470, 39, 449, 426, 434, 428, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (142123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 3, false⟩, [55, 436, 463, 10, 47, 439, 450], ⟨areaIndex (1, 3, 5), false, ((mkRat (419897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [55, 436, 463, 10, 52, 435], ⟨areaIndex (3, 4, 5), false, ((mkRat (245811) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [55, 473, 18, 460, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (239181) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [55, 473, 18, 460, 7, 458], ⟨areaIndex (0, 3, 6), true, ((mkRat (178431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 473, 18, 460, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (27727) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [56, 440, 23, 433, 458, 435, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (141807) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [472, 455, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (199637) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 479, 449], ⟨areaIndex (0, 3, 5), true, ((mkRat (387323) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [473, 460, 18], ⟨areaIndex (0, 4, 7), true, ((mkRat (833729) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [468, 10, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (345183) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 20, 475], ⟨areaIndex (0, 7, 9), true, ((mkRat (328123) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 481, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (327807) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [44, 468, 45], ⟨areaIndex (4, 5, 7), true, ((mkRat (345183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 484, 457, 458, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (193011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 5⟩), [464, 27, 24, 439, 476], ⟨areaIndex (1, 2, 4), true, ((mkRat (143099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 30, 7, 462], ⟨areaIndex (1, 3, 4), true, ((mkRat (431) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [444, 10, 27, 483, 477], ⟨areaIndex (0, 1, 5), true, ((mkRat (121747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [465, 10, 443, 483, 477], ⟨areaIndex (0, 2, 5), true, ((mkRat (18071) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 8⟩), [473, 19, 474, 18, 480], ⟨areaIndex (6, 7, 8), true, ((mkRat (163501) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [490, 483, 27, 4, 24, 7, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (15109) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 31, 7, 446, 10, 480], ⟨areaIndex (1, 3, 5), true, ((mkRat (257021) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [496, 18, 39, 482, 31, 458, 471], ⟨areaIndex (1, 3, 6), true, ((mkRat (119823) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [465, 18, 39, 489, 36, 458, 471], ⟨areaIndex (2, 3, 6), true, ((mkRat (142993) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [469, 18, 451, 458, 39, 484, 471], ⟨areaIndex (3, 4, 6), true, ((mkRat (67983) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [483, 25, 39, 454, 479, 24, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (58189) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [491, 500, 7, 31, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (57407) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [487, 500, 484, 39, 458, 501, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (73983) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [496, 483, 492], ⟨areaIndex (0, 1, 3), true, ((mkRat (766091) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 492, 500], ⟨areaIndex (0, 1, 6), true, ((mkRat (2649) 8000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [472, 504, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (79969) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [495, 493, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (531) 1250))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 479, 500], ⟨areaIndex (0, 3, 5), true, ((mkRat (387809) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [501, 10, 500], ⟨areaIndex (0, 4, 6), true, ((mkRat (10131) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [473, 508, 18], ⟨areaIndex (0, 4, 7), true, ((mkRat (834311) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [44, 55, 486], ⟨areaIndex (0, 4, 9), false, ((mkRat (133157) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [500, 18, 502], ⟨areaIndex (0, 5, 7), true, ((mkRat (11167) 31250))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [18, 19, 494], ⟨areaIndex (0, 7, 8), true, ((mkRat (349501) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [498, 25, 497], ⟨areaIndex (1, 2, 3), true, ((mkRat (475639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [478, 31, 500, 492, 7, 491, 499], ⟨areaIndex (3, 4, 5), true, ((mkRat (338159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 514, 10, 507, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (34951) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [515, 39, 500, 479, 509, 487, 488], ⟨areaIndex (4, 6, 7), true, ((mkRat (26099) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 516, 18, 508, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (443167) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 506 (0, 2, 4) true, [((mkRat (-531) 1250), []), (1, [1])]⟩,
    ⟨.endpoint 503 (0, 1, 3) false, [((mkRat (-766091) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 512 (0, 7, 8) true, [((mkRat (-349501) 1000000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 505 (0, 1, 7) false, [((mkRat (-79969) 100000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 13 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 35 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 513 (1, 2, 3) true, [((mkRat (-475639) 1000000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 40 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 29 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 504 (0, 1, 6) false, [((mkRat (-2649) 8000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 44 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 39 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 507 (0, 3, 5) true, [((mkRat (-387809) 1000000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 10 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 511 (0, 5, 7) false, [((mkRat (-11167) 31250), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 18 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 508 (0, 4, 6) false, [((mkRat (-10131) 31250), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 517 (0, 4, 6) false, [((mkRat (443167) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 485 (0, 4, 9) false, [((mkRat (-345183) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 510 (0, 4, 9) false, [((mkRat (133157) 250000), []), (1, [3, 13]), (-1, [12])]⟩,
    ⟨.endpoint 486 (0, 7, 9) true, [((mkRat (-328123) 1000000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 45 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 7, 4, 1) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [0, 3]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [((mkRat (-365211) 500000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [8])]⟩],
    [⟨0, 2, true, ((mkRat (25951) 250000))⟩,
    ⟨1, 1, true, ((mkRat (531) 1250))⟩,
    ⟨2, 0, true, ((mkRat (766091) 1000000))⟩,
    ⟨3, 9, false, ((mkRat (21411) 25000))⟩,
    ⟨3, 11, true, ((mkRat (45029) 62500))⟩,
    ⟨4, 0, true, ((mkRat (79969) 100000))⟩,
    ⟨5, 3, false, ((mkRat (64137) 250000))⟩,
    ⟨5, 10, true, ((mkRat (47639) 62500))⟩,
    ⟨6, 3, true, ((mkRat (95403) 1000000))⟩,
    ⟨7, 1, false, ((mkRat (891003) 1000000))⟩,
    ⟨8, 1, false, ((mkRat (435191) 500000))⟩,
    ⟨9, 9, true, ((mkRat (30933) 62500))⟩,
    ⟨9, 10, false, ((mkRat (175287) 200000))⟩,
    ⟨10, 0, false, ((mkRat (965663) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (342899) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (851781) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (470343) 1000000))⟩,
    ⟨14, 5, true, ((mkRat (200579) 500000))⟩,
    ⟨15, 4, true, ((mkRat (131271) 1000000))⟩,
    ⟨16, 5, true, ((mkRat (422313) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (26271) 100000))⟩,
    ⟨18, 6, true, ((mkRat (69851) 200000))⟩,
    ⟨19, 6, false, ((mkRat (563833) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (49299) 125000))⟩,
    ⟨21, 12, false, ((mkRat (751151) 1000000))⟩,
    ⟨22, 13, true, ((mkRat (261659) 500000))⟩,
    ⟨23, 13, true, ((mkRat (551359) 1000000))⟩,
    ⟨24, 2, false, ((mkRat (200417) 500000))⟩,
    ⟨25, 8, true, ((mkRat (901211) 1000000))⟩,
    ⟨26, 5, false, ((mkRat (609973) 1000000))⟩,
    ⟨27, 4, false, ((mkRat (299093) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (106849) 1000000))⟩,
    ⟨3, 9, false, ((mkRat (853423) 1000000))⟩,
    ⟨3, 11, true, ((mkRat (363373) 500000))⟩,
    ⟨5, 3, false, ((mkRat (25103) 100000))⟩,
    ⟨5, 10, true, ((mkRat (763333) 1000000))⟩,
    ⟨6, 3, true, ((mkRat (48153) 500000))⟩,
    ⟨8, 1, false, ((mkRat (433781) 500000))⟩,
    ⟨9, 9, true, ((mkRat (249903) 500000))⟩,
    ⟨9, 10, false, ((mkRat (875431) 1000000))⟩,
    ⟨10, 0, false, ((mkRat (192183) 200000))⟩,
    ⟨12, 13, false, ((mkRat (848741) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (462321) 1000000))⟩,
    ⟨15, 4, true, ((mkRat (133671) 1000000))⟩,
    ⟨16, 5, true, ((mkRat (424153) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (267559) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (349959) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (69903) 125000))⟩,
    ⟨20, 12, true, ((mkRat (199141) 500000))⟩,
    ⟨21, 12, false, ((mkRat (93211) 125000))⟩,
    ⟨23, 13, true, ((mkRat (554609) 1000000))⟩,
    ⟨24, 2, false, ((mkRat (100059) 250000))⟩,
    ⟨25, 8, true, ((mkRat (36249) 40000))⟩,
    ⟨26, 5, false, ((mkRat (151279) 250000))⟩,
    ⟨27, 4, false, ((mkRat (148007) 500000))⟩,
    ⟨0, 2, true, ((mkRat (26799) 250000))⟩,
    ⟨3, 9, false, ((mkRat (852183) 1000000))⟩,
    ⟨3, 11, true, ((mkRat (731019) 1000000))⟩,
    ⟨5, 3, false, ((mkRat (24819) 100000))⟩,
    ⟨5, 10, true, ((mkRat (764401) 1000000))⟩,
    ⟨6, 3, true, ((mkRat (48391) 500000))⟩,
    ⟨8, 1, false, ((mkRat (173103) 200000))⟩,
    ⟨9, 9, true, ((mkRat (250967) 500000))⟩,
    ⟨9, 10, false, ((mkRat (437583) 500000))⟩,
    ⟨10, 0, false, ((mkRat (479073) 500000))⟩,
    ⟨12, 13, false, ((mkRat (847693) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (14291) 31250))⟩,
    ⟨15, 4, true, ((mkRat (2681) 20000))⟩,
    ⟨16, 5, true, ((mkRat (106157) 250000))⟩,
    ⟨17, 7, true, ((mkRat (16791) 62500))⟩,
    ⟨18, 6, true, ((mkRat (350193) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (139167) 250000))⟩,
    ⟨20, 12, true, ((mkRat (398859) 1000000))⟩,
    ⟨21, 12, false, ((mkRat (743017) 1000000))⟩,
    ⟨23, 13, true, ((mkRat (34729) 62500))⟩,
    ⟨24, 2, false, ((mkRat (399919) 1000000))⟩,
    ⟨25, 8, true, ((mkRat (727) 800))⟩,
    ⟨26, 5, false, ((mkRat (603073) 1000000))⟩,
    ⟨27, 4, false, ((mkRat (7367) 25000))⟩],
    [((mkRat (79969) 100000), (mkRat (479073) 500000)), ((mkRat (531) 1250), (mkRat (173103) 200000)), ((mkRat (26799) 250000), (mkRat (399919) 1000000)), ((mkRat (48391) 500000), (mkRat (24819) 100000)), ((mkRat (2681) 20000), (mkRat (7367) 25000)), ((mkRat (106157) 250000), (mkRat (603073) 1000000)), ((mkRat (350193) 1000000), (mkRat (139167) 250000)), ((mkRat (16791) 62500), (mkRat (14291) 31250)), ((mkRat (727) 800), 1), ((mkRat (250967) 500000), (mkRat (852183) 1000000)), ((mkRat (764401) 1000000), (mkRat (437583) 500000)), ((mkRat (731019) 1000000), 1), ((mkRat (398859) 1000000), (mkRat (743017) 1000000)), ((mkRat (34729) 62500), (mkRat (847693) 1000000))]⟩⟩

def bittt_node_rmpppmmmmmpppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-258517384377) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-184916199) 781250000)),
    .box (0, 4, 9) false ((mkRat (-18847007433) 100000000000)),
    .box (1, 2, 9) true ((mkRat (-2113184199) 62500000000)),
    .box (1, 3, 5) false ((mkRat (93089149) 12500000000)),
    .box (1, 3, 6) false ((mkRat (5388906249) 125000000000)),
    .box (1, 5, 6) true ((mkRat (87631202039) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-9093296067) 100000000000)),
    .box (1, 5, 8) true ((mkRat (-130058261137) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-6512878323) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-36346192623) 250000000000)),
    .box (1, 6, 8) true ((mkRat (-4469742747) 20000000000)),
    .box (1, 6, 9) true ((mkRat (2428670157) 100000000000)),
    .box (2, 4, 5) true ((mkRat (33849399657) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-6770259317) 25000000000)),
    .box (2, 5, 8) false ((mkRat (-59831071427) 250000000000)),
    .box (2, 5, 9) false ((mkRat (-2235301597) 62500000000)),
    .box (2, 6, 7) false ((mkRat (-4410100839) 250000000000)),
    .box (2, 6, 8) false ((mkRat (2539509609) 62500000000)),
    .box (2, 7, 9) true ((mkRat (2265524911) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-90913742547) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-92834286377) 500000000000)),
    .box (3, 5, 9) false ((mkRat (6137067657) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-133265491793) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (582443349) 50000000000)),
    .box (4, 5, 6) true ((mkRat (8829169383) 200000000000)),
    .box (4, 5, 7) true ((mkRat (-55931439267) 250000000000)),
    .box (4, 5, 9) true ((mkRat (-31969311651) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-51208895433) 250000000000)),
    .box (4, 6, 9) true ((mkRat (864087849) 15625000000)),
    .box (5, 6, 7) true ((mkRat (9380595451) 500000000000)),
    .box (5, 6, 8) true ((mkRat (1963920841) 1000000000000)),
    .box (5, 6, 9) true ((mkRat (92240563) 12500000000)),
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .capacity ⟨(0, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (5357887473) 10000000000)),
    .capacity ⟨(1, 4, 7), [], 9, ((1, 7, 9), false)⟩ false ((mkRat (6855251541) 25000000000)),
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (3846959139) 20000000000)),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .mesh (0, 4, 7, 9, 5, 6) true,
    .mesh (0, 1, 7, 9, 5, 6) true],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (79969) 100000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (214396889) 2000000000))),
    (.cost (0, 1, 7) false [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 1, 8) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (31896355371) 100000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (531) 1250))),
    (.floor (0, 2, 5) true, ((mkRat (56369367) 312500000))),
    (.floor (0, 2, 7) true, ((mkRat (133263477) 625000000))),
    (.floor (0, 3, 4) true, ((mkRat (90074410339) 100000000000))),
    (.floor (0, 3, 5) true, ((mkRat (7669496727) 25000000000))),
    (.floor (0, 3, 7) true, ((mkRat (20403) 200000))),
    (.floor (0, 3, 8) true, ((mkRat (190511744223) 500000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (479073) 500000))),
    (.cap (0, 1, 6) false .box, ((mkRat (66671152191) 125000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (479073) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (209634200559) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (123703169591) 125000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (2943516881) 5000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (16583341719) 31250000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (237855455903) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (402208259571) 500000000000))),
    (.cap (0, 5, 7) false .box, ((mkRat (5357887473) 10000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (901263963) 1250000000))),
    (.cap (1, 5, 8) true .box, ((mkRat (119812587677) 250000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (9263280777) 20000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (427365681647) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (10858505449) 15625000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (25708875157) 50000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [28, 8, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (19029) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [38, 2, 19], ⟨areaIndex (0, 1, 6), true, ((mkRat (146599) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [55, 40, 26], ⟨areaIndex (0, 1, 9), false, ((mkRat (293073) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [60, 50, 26], ⟨areaIndex (0, 4, 9), false, ((mkRat (289711) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [14, 3, 1, 20, 60], ⟨areaIndex (0, 1, 5), true, ((mkRat (53859) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [10, 22, 12, 15, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (117961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [10, 26, 12, 18, 60], ⟨areaIndex (0, 3, 9), true, ((mkRat (147027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 9⟩), [33, 1, 37, 0, 71], ⟨areaIndex (1, 3, 4), true, ((mkRat (141637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [32, 73, 38, 0, 54], ⟨areaIndex (1, 3, 5), true, ((mkRat (79109) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 8⟩), [31, 34, 28, 36, 64], ⟨areaIndex (1, 2, 4), true, ((mkRat (152719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [45, 0, 76, 75, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (29309) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [46, 0, 77, 74, 58], ⟨areaIndex (1, 3, 6), true, ((mkRat (158033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [45, 1, 37, 10, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (319) 2000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [49, 1, 36, 16, 61], ⟨areaIndex (1, 4, 7), true, ((mkRat (1059) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [82, 26, 40, 16, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (110719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 4⟩), [42, 16, 44, 9, 66], ⟨areaIndex (0, 3, 7), true, ((mkRat (79573) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 7⟩), [79, 26, 40, 75, 71], ⟨areaIndex (3, 7, 9), true, ((mkRat (51229) 500000))⟩⟩,
    ⟨.relation (.six 0 1 3 4 7 9), [83, 0, 85, 1, 45, 3, 71], ⟨areaIndex (3, 4, 7), true, ((mkRat (74473) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [46, 1, 38, 10, 80, 14, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (4037) 20000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 5), [81, 20, 34, 84, 87, 16, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (23527) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [81, 26, 45, 3, 37, 84, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (5711) 40000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [87, 22, 46, 3, 38, 84, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (205513) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [41, 22, 46, 9, 43, 84, 62], ⟨areaIndex (2, 3, 6), true, ((mkRat (113061) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [88, 22, 48, 84, 46, 16, 62], ⟨areaIndex (3, 4, 6), true, ((mkRat (105657) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [82, 27, 40, 17, 37, 25, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (59829) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [86, 27, 93, 13, 45, 25, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (123373) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [11, 29, 46, 69, 74, 28, 63], ⟨areaIndex (0, 5, 6), true, ((mkRat (51937) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [45, 73, 18, 87, 75, 34, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (94663) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 4 7 8), [49, 73, 25, 34, 17, 39, 60], ⟨areaIndex (1, 5, 8), true, ((mkRat (241313) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [45, 70, 18, 90, 75, 35, 57], ⟨areaIndex (1, 6, 9), true, ((mkRat (56563) 500000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [10, 40, 45, 3, 75, 82, 72], ⟨areaIndex (1, 3, 7), true, ((mkRat (82603) 250000))⟩⟩,
    ⟨.relation (.six 1 9 0 4 7 8), [49, 5, 25, 37, 17, 40, 60], ⟨areaIndex (1, 8, 9), true, ((mkRat (126287) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [3, 45, 40, 10, 26, 81, 71], ⟨areaIndex (3, 4, 7), true, ((mkRat (69883) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [4, 45, 100, 10, 27, 81, 71], ⟨areaIndex (3, 4, 8), true, ((mkRat (329487) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [22, 102, 25, 92, 23, 101, 57], ⟨areaIndex (6, 7, 8), true, ((mkRat (61687) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [22, 45, 26, 92, 24, 101, 57], ⟨areaIndex (6, 7, 9), true, ((mkRat (2023) 20000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 7 9), [40, 17, 26, 36, 5, 49, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (125401) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 5), [87, 18, 11, 37, 73, 45, 53], ⟨areaIndex (4, 5, 9), true, ((mkRat (1547) 15625))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [81, 95, 10, 38, 1, 46, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (56873) 500000))⟩⟩,
    ⟨.relation (.six 5 6 1 2 3 7), [42, 38, 99, 43, 30, 46, 63], ⟨areaIndex (5, 6, 7), true, ((mkRat (144129) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [10, 52, 101, 27, 84, 105, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (143177) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [38, 73, 95], ⟨areaIndex (0, 1, 6), true, ((mkRat (19037) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [101, 10, 60], ⟨areaIndex (0, 3, 7), true, ((mkRat (298737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [107, 14, 95], ⟨areaIndex (0, 4, 6), true, ((mkRat (15531) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [106, 14, 21], ⟨areaIndex (0, 4, 9), true, ((mkRat (17813) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [60, 112, 22], ⟨areaIndex (4, 6, 7), false, ((mkRat (273901) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [95, 22, 108], ⟨areaIndex (0, 5, 7), true, ((mkRat (341003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [22, 23, 103], ⟨areaIndex (0, 7, 8), true, ((mkRat (154687) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [22, 24, 104], ⟨areaIndex (0, 7, 9), true, ((mkRat (5743) 20000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [94, 89, 40], ⟨areaIndex (1, 3, 7), true, ((mkRat (89787) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [109, 89, 100], ⟨areaIndex (1, 3, 8), true, ((mkRat (412239) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [40, 96, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (280663) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [40, 98, 104], ⟨areaIndex (1, 6, 7), true, ((mkRat (76819) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [91, 43, 46], ⟨areaIndex (2, 3, 5), true, ((mkRat (299061) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [93, 106, 51], ⟨areaIndex (4, 5, 7), true, ((mkRat (155833) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 90, 74, 110, 10, 81], ⟨areaIndex (3, 4, 6), true, ((mkRat (212837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [53, 90, 74, 110, 113, 37, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (134183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [54, 38, 95, 73, 10, 81, 124], ⟨areaIndex (3, 4, 5), true, ((mkRat (299517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [54, 38, 95, 73, 113, 37, 125], ⟨areaIndex (4, 5, 9), true, ((mkRat (33699) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 3, false⟩, [55, 120, 115, 73, 0, 111], ⟨areaIndex (0, 3, 5), true, ((mkRat (318193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [55, 121, 22, 110, 0, 111], ⟨areaIndex (0, 3, 6), true, ((mkRat (172587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [55, 40, 117, 5, 55], ⟨areaIndex (0, 1, 9), false, ((mkRat (144499) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [55, 40, 117, 5, 17, 36, 49], ⟨areaIndex (4, 8, 9), true, ((mkRat (75667) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [56, 100, 27, 5, 111, 118, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (76751) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [57, 126, 14, 128, 116, 47, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (158487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [58, 46, 95, 129, 16, 101, 123], ⟨areaIndex (4, 6, 7), true, ((mkRat (6236) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [58, 46, 95, 129, 113, 45, 127], ⟨areaIndex (4, 6, 9), true, ((mkRat (27117) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [58, 46, 95, 129, 116, 47, 133], ⟨areaIndex (6, 7, 8), true, ((mkRat (7319) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [58, 46, 95, 129, 117, 132, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (67173) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [60, 123, 115, 14, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (113779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [60, 123, 115, 14, 10, 111], ⟨areaIndex (0, 3, 5), true, ((mkRat (8801) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [60, 134, 22, 112, 10, 111], ⟨areaIndex (0, 3, 6), true, ((mkRat (185577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [60, 134, 22, 112, 60], ⟨areaIndex (0, 4, 6), false, ((mkRat (229659) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [60, 93, 117, 113, 60], ⟨areaIndex (0, 4, 9), false, ((mkRat (272307) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [61, 131, 27, 113, 111, 101, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (161349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [62, 108, 22, 95, 6, 122, 42], ⟨areaIndex (2, 3, 6), true, ((mkRat (128767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [65, 46, 43, 144, 7, 10, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (80453) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [65, 46, 43, 144, 8, 139], ⟨areaIndex (0, 5, 6), true, ((mkRat (53453) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [65, 46, 43, 144, 78, 81, 34], ⟨areaIndex (1, 4, 6), true, ((mkRat (118343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 8, true⟩, [65, 46, 43, 144, 31, 119, 97], ⟨areaIndex (1, 6, 8), true, ((mkRat (366529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [67, 131, 109, 45, 90, 147, 148], ⟨areaIndex (1, 6, 9), true, ((mkRat (85269) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 5, false⟩, [114, 137, 93, 135, 34, 38, 120], ⟨areaIndex (1, 5, 9), true, ((mkRat (139447) 1000000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 2), [93], ⟨areaIndex (0, 4, 7), true, ((mkRat (5313) 6250))⟩⟩,
    ⟨.relation (.mesh (0, 1, 7, 9, 5, 6) true 0), [138], ⟨areaIndex (0, 1, 7), true, ((mkRat (844201) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [28, 8, 138], ⟨areaIndex (0, 1, 2), true, ((mkRat (9679) 25000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [46, 140, 146], ⟨areaIndex (0, 3, 5), true, ((mkRat (385483) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [127, 14, 21], ⟨areaIndex (0, 4, 9), true, ((mkRat (80199) 250000))⟩⟩,
    ⟨.relation (.fan (0, 5, 7) 6), [146, 22, 108], ⟨areaIndex (0, 5, 7), true, ((mkRat (68807) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [22, 23, 136], ⟨areaIndex (0, 7, 8), true, ((mkRat (16619) 50000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [22, 24, 137], ⟨areaIndex (0, 7, 9), true, ((mkRat (160173) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [143, 89, 40], ⟨areaIndex (1, 3, 7), true, ((mkRat (99281) 250000))⟩⟩,
    ⟨.relation (.fan (1, 5, 7) 9), [40, 150, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (325447) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [40, 149, 137], ⟨areaIndex (1, 6, 7), true, ((mkRat (99471) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [45, 109, 131], ⟨areaIndex (3, 4, 8), true, ((mkRat (387511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [10, 22, 111, 145, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (47273) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [10, 157, 111, 17, 60], ⟨areaIndex (0, 3, 8), true, ((mkRat (66573) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [45, 1, 37, 10, 142], ⟨areaIndex (1, 3, 4), true, ((mkRat (84847) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [49, 1, 36, 151, 61], ⟨areaIndex (1, 4, 7), true, ((mkRat (109031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 7⟩), [34, 156, 160, 14, 68], ⟨areaIndex (0, 1, 5), true, ((mkRat (12109) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [46, 1, 38, 10, 90, 14, 141], ⟨areaIndex (1, 3, 5), true, ((mkRat (121409) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 5), [165, 156, 34, 111, 168, 151, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (152679) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 8), [165, 157, 162, 152, 36, 111, 60], ⟨areaIndex (1, 3, 8), true, ((mkRat (108081) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [165, 158, 45, 152, 37, 111, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (21107) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [168, 22, 46, 152, 38, 111, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (240533) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [169, 22, 107, 111, 46, 151, 62], ⟨areaIndex (3, 4, 6), true, ((mkRat (32997) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 7 9), [159, 27, 40, 164, 171, 157, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (85021) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [166, 27, 40, 17, 37, 157, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (5037) 40000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [154, 29, 46, 153, 163, 28, 63], ⟨areaIndex (0, 5, 6), true, ((mkRat (124049) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [22, 170, 157, 172, 23, 159, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (40987) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [22, 171, 158, 172, 24, 159, 53], ⟨areaIndex (6, 7, 9), true, ((mkRat (27071) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [152, 45, 40, 10, 158, 165, 130], ⟨areaIndex (3, 4, 7), true, ((mkRat (374813) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [165, 176, 10, 38, 1, 46, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (4737) 40000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [179, 176, 151, 46, 111, 180, 57], ⟨areaIndex (5, 6, 7), true, ((mkRat (162617) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [38, 167, 176], ⟨areaIndex (0, 1, 6), true, ((mkRat (338139) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [150, 167, 21], ⟨areaIndex (0, 1, 9), true, ((mkRat (353537) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [161, 55, 22], ⟨areaIndex (0, 1, 6), false, ((mkRat (233631) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [179, 10, 60], ⟨areaIndex (0, 3, 7), true, ((mkRat (64827) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [46, 163, 176], ⟨areaIndex (0, 3, 5), true, ((mkRat (406141) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [180, 14, 176], ⟨areaIndex (0, 4, 6), true, ((mkRat (167737) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [60, 187, 22], ⟨areaIndex (4, 6, 7), false, ((mkRat (130737) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [176, 22, 181], ⟨areaIndex (0, 5, 7), true, ((mkRat (189833) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [22, 23, 177], ⟨areaIndex (0, 7, 8), true, ((mkRat (87487) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [22, 24, 178], ⟨areaIndex (0, 7, 9), true, ((mkRat (64271) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [174, 171, 40], ⟨areaIndex (1, 3, 7), true, ((mkRat (215949) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [40, 149, 178], ⟨areaIndex (1, 6, 7), true, ((mkRat (398893) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 174, 175], ⟨areaIndex (3, 4, 7), true, ((mkRat (388967) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [175, 127, 51], ⟨areaIndex (4, 5, 7), true, ((mkRat (353721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [53, 172, 163, 182, 155, 37, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (30037) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [184, 38, 176, 167, 10, 165, 173], ⟨areaIndex (3, 4, 5), true, ((mkRat (339629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [184, 38, 176, 167, 155, 37, 196], ⟨areaIndex (4, 5, 9), true, ((mkRat (76579) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [55, 193, 22, 182, 0, 185], ⟨areaIndex (0, 3, 6), true, ((mkRat (19201) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [55, 40, 191, 183, 55], ⟨areaIndex (0, 1, 9), false, ((mkRat (543791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 7, false⟩, [55, 40, 191, 183, 185, 192], ⟨areaIndex (3, 7, 9), true, ((mkRat (44079) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [57, 197, 14, 186, 57], ⟨areaIndex (0, 3, 5), false, ((mkRat (556997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [202, 46, 176, 199, 152, 192, 160], ⟨areaIndex (1, 6, 7), true, ((mkRat (435769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [202, 46, 176, 199, 151, 194, 195], ⟨areaIndex (4, 6, 7), true, ((mkRat (222223) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [202, 46, 176, 199, 155, 45, 198], ⟨areaIndex (4, 6, 9), true, ((mkRat (37943) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [202, 46, 176, 199, 191, 201, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (149683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 7, true⟩, [60, 195, 189, 14, 60], ⟨areaIndex (0, 5, 7), false, ((mkRat (504701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 4, 7, false⟩, [60, 195, 189, 14, 60], ⟨areaIndex (4, 5, 7), false, ((mkRat (119689) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [60, 204, 22, 187, 10, 185], ⟨areaIndex (0, 3, 6), true, ((mkRat (202337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [60, 204, 22, 187, 60], ⟨areaIndex (0, 4, 6), false, ((mkRat (51747) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 1, 3, false⟩, [60, 204, 22, 187, 53, 165, 192], ⟨areaIndex (1, 3, 6), false, ((mkRat (44721) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 7, 8, false⟩, [60, 204, 22, 187, 190, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (43141) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [60, 175, 191, 155, 60], ⟨areaIndex (0, 4, 9), false, ((mkRat (252071) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 5, false⟩, [188, 206, 175, 205, 34, 38, 160], ⟨areaIndex (1, 5, 9), true, ((mkRat (160461) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [203, 182, 22], ⟨areaIndex (0, 1, 7), true, ((mkRat (216727) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [55, 203, 22], ⟨areaIndex (0, 1, 6), false, ((mkRat (429377) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [46, 209, 176], ⟨areaIndex (0, 3, 5), true, ((mkRat (209693) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [210, 180, 14], ⟨areaIndex (0, 5, 6), false, ((mkRat (202551) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [204, 187, 22], ⟨areaIndex (0, 4, 7), true, ((mkRat (21823) 25000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [22, 23, 212], ⟨areaIndex (0, 7, 8), true, ((mkRat (89641) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [22, 24, 206], ⟨areaIndex (0, 7, 9), true, ((mkRat (335683) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [201, 171, 40], ⟨areaIndex (1, 3, 7), true, ((mkRat (109543) 250000))⟩⟩,
    ⟨.relation (.fan (1, 5, 7) 9), [40, 214, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (346461) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [10, 220, 185, 17, 60], ⟨areaIndex (0, 3, 8), true, ((mkRat (5759) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [45, 1, 37, 10, 213], ⟨areaIndex (1, 3, 4), true, ((mkRat (183317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [49, 1, 36, 219, 61], ⟨areaIndex (1, 4, 7), true, ((mkRat (111671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 7⟩), [34, 189, 223, 14, 208], ⟨areaIndex (0, 1, 5), true, ((mkRat (35263) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [46, 182, 38, 209, 218], ⟨areaIndex (1, 3, 6), true, ((mkRat (62039) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [46, 182, 38, 209, 211], ⟨areaIndex (0, 5, 6), true, ((mkRat (70247) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [46, 1, 38, 10, 228, 14, 210], ⟨areaIndex (1, 3, 5), true, ((mkRat (278993) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 5), [225, 189, 34, 185, 230, 219, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (358277) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [225, 221, 45, 215, 37, 185, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (1811) 10000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [230, 22, 46, 215, 38, 185, 207], ⟨areaIndex (1, 3, 6), true, ((mkRat (270879) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [231, 22, 180, 185, 46, 219, 207], ⟨areaIndex (3, 4, 6), true, ((mkRat (12117) 40000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 7 9), [222, 27, 40, 224, 232, 220, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (189907) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [215, 45, 40, 10, 221, 225, 200], ⟨areaIndex (3, 4, 7), true, ((mkRat (103867) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [225, 229, 10, 38, 1, 46, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (24667) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [236, 229, 219, 46, 185, 237, 57], ⟨areaIndex (5, 6, 7), true, ((mkRat (181411) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [230, 217, 227], ⟨areaIndex (0, 1, 3), true, ((mkRat (839431) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [38, 227, 229], ⟨areaIndex (0, 1, 6), true, ((mkRat (187273) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [203, 240, 22], ⟨areaIndex (0, 1, 7), true, ((mkRat (180663) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [236, 10, 60], ⟨areaIndex (0, 3, 7), true, ((mkRat (36479) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [46, 209, 229], ⟨areaIndex (0, 3, 5), true, ((mkRat (435831) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [237, 14, 229], ⟨areaIndex (0, 4, 6), true, ((mkRat (356829) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [204, 244, 22], ⟨areaIndex (0, 4, 7), true, ((mkRat (35771) 40000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [229, 22, 238], ⟨areaIndex (0, 5, 7), true, ((mkRat (82981) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [235, 232, 40], ⟨areaIndex (1, 3, 7), true, ((mkRat (464007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 7, true⟩, [53, 233, 209, 240, 241, 247], ⟨areaIndex (1, 6, 7), true, ((mkRat (436761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [53, 233, 209, 240, 245, 226, 236], ⟨areaIndex (4, 6, 7), true, ((mkRat (225839) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [216, 38, 229, 227, 10, 225, 234], ⟨areaIndex (3, 4, 5), true, ((mkRat (188999) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [216, 38, 229, 227, 245, 226, 249], ⟨areaIndex (4, 5, 7), true, ((mkRat (392871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [55, 248, 22, 240, 239, 242], ⟨areaIndex (0, 3, 6), true, ((mkRat (56019) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [57, 250, 14, 243, 57], ⟨areaIndex (0, 3, 5), false, ((mkRat (129657) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [253, 46, 229, 252, 241, 247, 223], ⟨areaIndex (1, 6, 7), true, ((mkRat (239079) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [60, 251, 246, 14, 55, 226], ⟨areaIndex (1, 5, 7), false, ((mkRat (397953) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [254, 240, 22], ⟨areaIndex (0, 1, 7), true, ((mkRat (118213) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [55, 254, 22], ⟨areaIndex (0, 1, 6), false, ((mkRat (96747) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 7⟩), [38, 256, 254, 227, 257], ⟨areaIndex (1, 5, 7), true, ((mkRat (401551) 1000000))⟩⟩]⟩, .interval 258 255⟩

def bittt_node_rmpppmmmmmpppStage0Input : Box := [((mkRat (694899) 1000000), 1), ((mkRat (175943) 500000), (mkRat (917939) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198447) 500000)), ((mkRat (63537) 500000), (mkRat (374921) 1000000)), ((mkRat (91611) 250000), (mkRat (702629) 1000000)), ((mkRat (154341) 500000), (mkRat (690509) 1000000)), ((mkRat (227959) 1000000), (mkRat (269477) 500000)), ((mkRat (10801) 12500), 1), ((mkRat (109303) 250000), (mkRat (869181) 1000000)), ((mkRat (205743) 500000), (mkRat (87889) 100000)), ((mkRat (613819) 1000000), 1), ((mkRat (377067) 1000000), (mkRat (210927) 250000)), ((mkRat (246621) 500000), (mkRat (108039) 125000))]

def bittt_node_rmpppmmmmmpppStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmpppmmmmmpppStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmmpppStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmmpppStage0Facts1 : List SFact := bittt_node_rmpppmmmmmpppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpppStage0Facts0
theorem bittt_node_rmpppmmmmmpppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts0 bittt_node_rmpppmmmmmpppStage0SignData1 = some bittt_node_rmpppmmmmmpppStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmmpppStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmmpppStage0Facts2 : List SFact := bittt_node_rmpppmmmmmpppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpppStage0Facts1
theorem bittt_node_rmpppmmmmmpppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts1 bittt_node_rmpppmmmmmpppStage0SignData2 = some bittt_node_rmpppmmmmmpppStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmmpppStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmmpppStage0Facts3 : List SFact := bittt_node_rmpppmmmmmpppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpppStage0Facts2
theorem bittt_node_rmpppmmmmmpppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts2 bittt_node_rmpppmmmmmpppStage0SignData3 = some bittt_node_rmpppmmmmmpppStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmmpppStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmmpppStage0Facts4 : List SFact := bittt_node_rmpppmmmmmpppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpppStage0Facts3
theorem bittt_node_rmpppmmmmmpppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts3 bittt_node_rmpppmmmmmpppStage0SignData4 = some bittt_node_rmpppmmmmmpppStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmmpppStage0.signs.drop 32).take 8
def bittt_node_rmpppmmmmmpppStage0Facts5 : List SFact := bittt_node_rmpppmmmmmpppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpppStage0Facts4
theorem bittt_node_rmpppmmmmmpppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts4 bittt_node_rmpppmmmmmpppStage0SignData5 = some bittt_node_rmpppmmmmmpppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts0 bittt_node_rmpppmmmmmpppStage0.signs = some bittt_node_rmpppmmmmmpppStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmmpppStage0SignData1 ++ (bittt_node_rmpppmmmmmpppStage0SignData2 ++ (bittt_node_rmpppmmmmmpppStage0SignData3 ++ (bittt_node_rmpppmmmmmpppStage0SignData4 ++ (bittt_node_rmpppmmmmmpppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmmpppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts0 steps = some bittt_node_rmpppmmmmmpppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmmpppStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmmpppStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmmpppStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmmpppStage0Signs4_checked (bittt_node_rmpppmmmmmpppStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmmpppStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage0.area.seeds (48,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Seeds_checked : bittt_node_rmpppmmmmmpppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmpppStage0Seeds0_checked, bittt_node_rmpppmmmmmpppStage0Seeds1_checked, bittt_node_rmpppmmmmmpppStage0Seeds2_checked, bittt_node_rmpppmmmmmpppStage0Seeds3_checked, bittt_node_rmpppmmmmmpppStage0Seeds4_checked, bittt_node_rmpppmmmmmpppStage0Seeds5_checked, bittt_node_rmpppmmmmmpppStage0Seeds6_checked]

def bittt_node_rmpppmmmmmpppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (694899) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (16118314173) 125000000000))⟩,
    ⟨34, true, ((mkRat (95266909697) 113375000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (823) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (198447) 500000))⟩,
    ⟨16, false, ((mkRat (690509) 1000000))⟩,
    ⟨17, false, (1)⟩,
    ⟨34, false, ((mkRat (990577891) 1000000000))⟩,
    ⟨35, false, ((mkRat (344877375919) 500000000000))⟩,
    ⟨47, false, ((mkRat (239834821) 250000000))⟩,
    ⟨48, false, ((mkRat (821804833) 1000000000))⟩,
    ⟨123, false, ((mkRat (89534547557) 113375000000))⟩,
    ⟨234, false, ((mkRat (85291469057) 113375000000))⟩,
    ⟨57, false, ((mkRat (29367) 50000))⟩,
    ⟨46, false, ((mkRat (29367) 50000))⟩,
    ⟨49, false, ((mkRat (29367) 50000))⟩,
    ⟨15, true, ((mkRat (23581) 250000))⟩,
    ⟨36, true, ((mkRat (21701) 200000))⟩,
    ⟨38, true, ((mkRat (77913) 250000))⟩,
    ⟨135, true, ((mkRat (21259) 200000))⟩,
    ⟨136, true, ((mkRat (55207) 500000))⟩,
    ⟨37, true, ((mkRat (138367) 1000000))⟩,
    ⟨134, true, ((mkRat (2309) 15625))⟩,
    ⟨348, true, ((mkRat (28329) 100000))⟩,
    ⟨489, true, ((mkRat (23581) 250000))⟩,
    ⟨135, true, ((mkRat (165259) 1000000))⟩,
    ⟨345, true, ((mkRat (38021) 200000))⟩,
    ⟨136, true, ((mkRat (31593) 200000))⟩,
    ⟨346, true, ((mkRat (7293) 40000))⟩,
    ⟨379, true, ((mkRat (49207) 500000))⟩,
    ⟨157, true, ((mkRat (176859) 1000000))⟩,
    ⟨167, true, ((mkRat (222813) 1000000))⟩,
    ⟨678, true, ((mkRat (52071) 500000))⟩,
    ⟨137, true, ((mkRat (60457) 250000))⟩,
    ⟨456, true, ((mkRat (50269) 500000))⟩,
    ⟨567, true, ((mkRat (1836) 15625))⟩,
    ⟨16, true, ((mkRat (70081) 250000))⟩,
    ⟨16, false, ((mkRat (684187) 1000000))⟩,
    ⟨37, true, ((mkRat (79971) 500000))⟩,
    ⟨35, true, ((mkRat (58901) 200000))⟩,
    ⟨46, true, ((mkRat (143269) 500000))⟩,
    ⟨57, true, ((mkRat (18969) 62500))⟩,
    ⟨78, true, ((mkRat (145071) 500000))⟩,
    ⟨347, true, ((mkRat (142207) 500000))⟩,
    ⟨459, true, ((mkRat (61869) 500000))⟩,
    ⟨345, true, ((mkRat (246669) 1000000))⟩,
    ⟨36, true, ((mkRat (109461) 1000000))⟩,
    ⟨35, false, ((mkRat (650909) 1000000))⟩,
    ⟨578, true, ((mkRat (142091) 1000000))⟩,
    ⟨167, true, ((mkRat (260029) 1000000))⟩,
    ⟨467, true, ((mkRat (178749) 500000))⟩,
    ⟨678, true, ((mkRat (64711) 500000))⟩,
    ⟨679, true, ((mkRat (30087) 250000))⟩,
    ⟨15, true, ((mkRat (96699) 1000000))⟩,
    ⟨16, false, ((mkRat (142221) 250000))⟩,
    ⟨36, true, ((mkRat (12923) 100000))⟩,
    ⟨46, false, ((mkRat (254421) 500000))⟩,
    ⟨379, true, ((mkRat (15293) 125000))⟩,
    ⟨236, true, ((mkRat (122451) 1000000))⟩,
    ⟨47, true, ((mkRat (411711) 500000))⟩,
    ⟨35, true, ((mkRat (31523) 100000))⟩,
    ⟨49, true, ((mkRat (154869) 500000))⟩,
    ⟨78, true, ((mkRat (157711) 500000))⟩,
    ⟨79, true, ((mkRat (76587) 250000))⟩,
    ⟨235, true, ((mkRat (308451) 1000000))⟩,
    ⟨347, true, ((mkRat (38543) 125000))⟩,
    ⟨457, true, ((mkRat (154869) 500000))⟩,
    ⟨489, true, ((mkRat (12163) 125000))⟩,
    ⟨135, true, ((mkRat (49861) 250000))⟩,
    ⟨157, true, ((mkRat (27437) 125000))⟩,
    ⟨136, true, ((mkRat (83397) 500000))⟩,
    ⟨346, true, ((mkRat (196817) 1000000))⟩,
    ⟨137, true, ((mkRat (49049) 200000))⟩,
    ⟨567, true, ((mkRat (15311) 125000))⟩,
    ⟨37, true, ((mkRat (94643) 500000))⟩,
    ⟨57, false, ((mkRat (278301) 500000))⟩,
    ⟨49, false, ((mkRat (69999) 125000))⟩,
    ⟨57, true, ((mkRat (38561) 125000))⟩,
    ⟨459, true, ((mkRat (136227) 1000000))⟩,
    ⟨345, true, ((mkRat (269321) 1000000))⟩,
    ⟨35, false, ((mkRat (628257) 1000000))⟩,
    ⟨578, true, ((mkRat (2398) 15625))⟩,
    ⟨167, true, ((mkRat (293547) 1000000))⟩,
    ⟨467, true, ((mkRat (384877) 1000000))⟩,
    ⟨678, true, ((mkRat (138363) 1000000))⟩,
    ⟨679, true, ((mkRat (5157) 40000))⟩,
    ⟨15, true, ((mkRat (48591) 500000))⟩,
    ⟨16, false, ((mkRat (108069) 200000))⟩,
    ⟨36, true, ((mkRat (68997) 500000))⟩,
    ⟨46, false, ((mkRat (481463) 1000000))⟩,
    ⟨379, true, ((mkRat (12877) 100000))⟩,
    ⟨236, true, ((mkRat (64499) 500000))⟩,
    ⟨35, true, ((mkRat (161997) 500000))⟩,
    ⟨49, true, ((mkRat (322227) 1000000))⟩,
    ⟨78, true, ((mkRat (324363) 1000000))⟩,
    ⟨79, true, ((mkRat (12597) 40000))⟩,
    ⟨235, true, ((mkRat (157499) 500000))⟩,
    ⟨347, true, ((mkRat (31477) 100000))⟩,
    ⟨457, true, ((mkRat (322227) 1000000))⟩,
    ⟨134, true, ((mkRat (154993) 1000000))⟩,
    ⟨489, true, ((mkRat (49257) 500000))⟩,
    ⟨678, true, ((mkRat (69573) 500000))⟩,
    ⟨135, true, ((mkRat (212491) 1000000))⟩,
    ⟨157, true, ((mkRat (47883) 200000))⟩,
    ⟨136, true, ((mkRat (11443) 62500))⟩,
    ⟨346, true, ((mkRat (216771) 1000000))⟩,
    ⟨245, true, ((mkRat (63713) 500000))⟩,
    ⟨137, true, ((mkRat (52419) 200000))⟩,
    ⟨456, true, ((mkRat (101209) 1000000))⟩,
    ⟨567, true, ((mkRat (63099) 500000))⟩,
    ⟨37, true, ((mkRat (3058) 15625))⟩,
    ⟨46, true, ((mkRat (287209) 1000000))⟩,
    ⟨57, false, ((mkRat (544113) 1000000))⟩,
    ⟨49, false, ((mkRat (110283) 200000))⟩,
    ⟨57, true, ((mkRat (156099) 500000))⟩,
    ⟨78, true, ((mkRat (162573) 500000))⟩,
    ⟨459, true, ((mkRat (35427) 250000))⟩,
    ⟨345, true, ((mkRat (5681) 20000))⟩,
    ⟨35, false, ((mkRat (76691) 125000))⟩,
    ⟨678, true, ((mkRat (143801) 1000000))⟩,
    ⟨167, true, ((mkRat (311759) 1000000))⟩,
    ⟨467, true, ((mkRat (393549) 1000000))⟩,
    ⟨679, true, ((mkRat (66031) 500000))⟩,
    ⟨15, true, ((mkRat (48771) 500000))⟩,
    ⟨345, false, ((mkRat (67709) 125000))⟩,
    ⟨16, false, ((mkRat (106261) 200000))⟩,
    ⟨36, true, ((mkRat (2801) 20000))⟩,
    ⟨46, false, ((mkRat (472791) 1000000))⟩,
    ⟨379, true, ((mkRat (130409) 1000000))⟩,
    ⟨236, true, ((mkRat (130943) 1000000))⟩,
    ⟨35, true, ((mkRat (6521) 20000))⟩,
    ⟨49, true, ((mkRat (81927) 250000))⟩,
    ⟨78, true, ((mkRat (329801) 1000000))⟩,
    ⟨79, true, ((mkRat (159031) 500000))⟩,
    ⟨235, true, ((mkRat (316943) 1000000))⟩,
    ⟨347, true, ((mkRat (316409) 1000000))⟩,
    ⟨457, true, ((mkRat (81927) 250000))⟩,
    ⟨134, true, ((mkRat (39351) 250000))⟩,
    ⟨489, true, ((mkRat (49523) 500000))⟩,
    ⟨25, true, ((mkRat (131117) 1000000))⟩,
    ⟨678, true, ((mkRat (144309) 1000000))⟩,
    ⟨135, true, ((mkRat (109797) 500000))⟩,
    ⟨157, true, ((mkRat (124059) 500000))⟩,
    ⟨136, true, ((mkRat (189603) 1000000))⟩,
    ⟨346, true, ((mkRat (225693) 1000000))⟩,
    ⟨245, true, ((mkRat (6413) 50000))⟩,
    ⟨137, true, ((mkRat (53451) 200000))⟩,
    ⟨456, true, ((mkRat (101433) 1000000))⟩,
    ⟨567, true, ((mkRat (127053) 1000000))⟩,
    ⟨37, true, ((mkRat (197351) 1000000))⟩,
    ⟨46, true, ((mkRat (287433) 1000000))⟩,
    ⟨57, false, ((mkRat (67329) 125000))⟩,
    ⟨49, false, ((mkRat (274139) 500000))⟩,
    ⟨57, true, ((mkRat (313053) 1000000))⟩,
    ⟨78, true, ((mkRat (330309) 1000000))⟩,
    ⟨459, true, ((mkRat (7227) 50000))⟩,
    ⟨345, true, ((mkRat (4523) 15625))⟩,
    ⟨35, false, ((mkRat (304053) 500000))⟩,
    ⟨678, true, ((mkRat (36767) 250000))⟩,
    ⟨167, true, ((mkRat (63847) 200000))⟩,
    ⟨467, true, ((mkRat (7931) 20000))⟩,
    ⟨679, true, ((mkRat (6657) 50000))⟩,
    ⟨15, true, ((mkRat (781) 8000))⟩,
    ⟨345, false, ((mkRat (54063) 100000))⟩,
    ⟨16, false, ((mkRat (528177) 1000000))⟩,
    ⟨36, true, ((mkRat (140587) 1000000))⟩,
    ⟨46, false, ((mkRat (46979) 100000))⟩,
    ⟨379, true, ((mkRat (65429) 500000))⟩,
    ⟨236, true, ((mkRat (26333) 200000))⟩,
    ⟨16, true, ((mkRat (2269) 8000))⟩,
    ⟨17, true, ((mkRat (34793) 50000))⟩,
    ⟨35, true, ((mkRat (326587) 1000000))⟩,
    ⟨49, true, ((mkRat (16527) 50000))⟩,
    ⟨78, true, ((mkRat (83267) 250000))⟩,
    ⟨79, true, ((mkRat (15957) 50000))⟩,
    ⟨235, true, ((mkRat (63533) 200000))⟩,
    ⟨347, true, ((mkRat (158429) 500000))⟩,
    ⟨457, true, ((mkRat (16527) 50000))⟩,
    ⟨15, true, ((mkRat (19561) 200000))⟩,
    ⟨134, true, ((mkRat (31661) 200000))⟩,
    ⟨489, true, ((mkRat (2483) 25000))⟩,
    ⟨25, true, ((mkRat (1057) 8000))⟩,
    ⟨135, true, ((mkRat (222287) 1000000))⟩,
    ⟨157, true, ((mkRat (31419) 125000))⟩,
    ⟨136, true, ((mkRat (192601) 1000000))⟩,
    ⟨346, true, ((mkRat (57329) 250000))⟩,
    ⟨245, true, ((mkRat (25721) 200000))⟩,
    ⟨137, true, ((mkRat (134689) 500000))⟩,
    ⟨456, true, ((mkRat (101517) 1000000))⟩,
    ⟨567, true, ((mkRat (127279) 1000000))⟩,
    ⟨16, true, ((mkRat (56761) 200000))⟩,
    ⟨17, true, ((mkRat (17401) 25000))⟩,
    ⟨37, true, ((mkRat (989) 5000))⟩,
    ⟨46, true, ((mkRat (287517) 1000000))⟩,
    ⟨57, false, ((mkRat (2679) 5000))⟩,
    ⟨49, false, ((mkRat (342) 625))⟩,
    ⟨57, true, ((mkRat (313279) 1000000))⟩,
    ⟨459, true, ((mkRat (72901) 500000))⟩,
    ⟨345, true, ((mkRat (58307) 200000))⟩,
    ⟨35, false, ((mkRat (606043) 1000000))⟩,
    ⟨678, true, ((mkRat (5943) 40000))⟩,
    ⟨167, true, ((mkRat (322357) 1000000))⟩,
    ⟨467, true, ((mkRat (198883) 500000))⟩,
    ⟨679, true, ((mkRat (133511) 1000000))⟩,
    ⟨15, true, ((mkRat (19569) 200000))⟩,
    ⟨345, false, ((mkRat (540353) 1000000))⟩,
    ⟨16, false, ((mkRat (526909) 1000000))⟩,
    ⟨36, true, ((mkRat (140739) 1000000))⟩,
    ⟨46, false, ((mkRat (234287) 500000))⟩,
    ⟨379, true, ((mkRat (65499) 500000))⟩,
    ⟨236, true, ((mkRat (26399) 200000))⟩,
    ⟨12, true, ((mkRat (32297) 100000))⟩,
    ⟨16, true, ((mkRat (56769) 200000))⟩,
    ⟨17, true, ((mkRat (349601) 500000))⟩,
    ⟨35, true, ((mkRat (326739) 1000000))⟩,
    ⟨49, true, ((mkRat (165901) 500000))⟩,
    ⟨78, true, ((mkRat (13383) 40000))⟩,
    ⟨79, true, ((mkRat (319511) 1000000))⟩,
    ⟨235, true, ((mkRat (63599) 200000))⟩,
    ⟨347, true, ((mkRat (158499) 500000))⟩,
    ⟨457, true, ((mkRat (165901) 500000))⟩,
    ⟨15, true, ((mkRat (98151) 1000000))⟩,
    ⟨134, true, ((mkRat (19827) 125000))⟩,
    ⟨489, true, ((mkRat (99443) 1000000))⟩,
    ⟨25, true, ((mkRat (66247) 500000))⟩,
    ⟨135, true, ((mkRat (111729) 500000))⟩,
    ⟨157, true, ((mkRat (252669) 1000000))⟩,
    ⟨136, true, ((mkRat (2431) 12500))⟩,
    ⟨346, true, ((mkRat (115501) 500000))⟩,
    ⟨56, true, ((mkRat (18617) 200000))⟩,
    ⟨245, true, ((mkRat (25747) 200000))⟩,
    ⟨137, true, ((mkRat (270553) 1000000))⟩,
    ⟨456, true, ((mkRat (101559) 1000000))⟩,
    ⟨567, true, ((mkRat (63687) 500000))⟩,
    ⟨16, true, ((mkRat (71059) 250000))⟩,
    ⟨17, true, ((mkRat (699593) 1000000))⟩,
    ⟨37, true, ((mkRat (9897) 50000))⟩,
    ⟨35, true, ((mkRat (40853) 125000))⟩,
    ⟨46, true, ((mkRat (71911) 250000))⟩,
    ⟨57, false, ((mkRat (267269) 500000))⟩,
    ⟨49, false, ((mkRat (546829) 1000000))⟩,
    ⟨57, true, ((mkRat (313459) 1000000))⟩,
    ⟨459, true, ((mkRat (73181) 500000))⟩,
    ⟨345, true, ((mkRat (146207) 500000))⟩,
    ⟨35, false, ((mkRat (151291) 250000))⟩,
    ⟨678, true, ((mkRat (29867) 200000))⟩,
    ⟨167, true, ((mkRat (324101) 1000000))⟩,
    ⟨467, true, ((mkRat (199133) 500000))⟩,
    ⟨679, true, ((mkRat (66827) 500000))⟩,
    ⟨15, true, ((mkRat (98207) 1000000))⟩,
    ⟨345, false, ((mkRat (270077) 500000))⟩,
    ⟨16, false, ((mkRat (131597) 250000))⟩,
    ⟨36, true, ((mkRat (140807) 1000000))⟩,
    ⟨46, false, ((mkRat (234037) 500000))⟩,
    ⟨379, true, ((mkRat (131047) 1000000))⟩,
    ⟨236, true, ((mkRat (26429) 200000))⟩,
    ⟨12, true, ((mkRat (323701) 1000000))⟩,
    ⟨16, true, ((mkRat (71073) 250000))⟩,
    ⟨17, true, ((mkRat (701393) 1000000))⟩,
    ⟨35, true, ((mkRat (81723) 250000))⟩,
    ⟨49, true, ((mkRat (166181) 500000))⟩,
    ⟨78, true, ((mkRat (67067) 200000))⟩,
    ⟨79, true, ((mkRat (159827) 500000))⟩,
    ⟨235, true, ((mkRat (63629) 200000))⟩,
    ⟨347, true, ((mkRat (317047) 1000000))⟩,
    ⟨457, true, ((mkRat (166181) 500000))⟩,
    ⟨15, true, ((mkRat (98381) 1000000))⟩,
    ⟨134, true, ((mkRat (39681) 250000))⟩,
    ⟨489, true, ((mkRat (99497) 1000000))⟩,
    ⟨25, true, ((mkRat (33171) 250000))⟩,
    ⟨135, true, ((mkRat (224071) 1000000))⟩,
    ⟨157, true, ((mkRat (31663) 125000))⟩,
    ⟨136, true, ((mkRat (48863) 250000))⟩,
    ⟨346, true, ((mkRat (115871) 500000))⟩,
    ⟨56, true, ((mkRat (93197) 1000000))⟩,
    ⟨245, true, ((mkRat (128793) 1000000))⟩,
    ⟨137, true, ((mkRat (271133) 1000000))⟩,
    ⟨456, true, ((mkRat (101587) 1000000))⟩,
    ⟨567, true, ((mkRat (63717) 500000))⟩,
    ⟨16, true, ((mkRat (142289) 500000))⟩,
    ⟨17, true, ((mkRat (701679) 1000000))⟩,
    ⟨37, true, ((mkRat (197989) 1000000))⟩,
    ⟨35, true, ((mkRat (81751) 250000))⟩,
    ⟨46, true, ((mkRat (35973) 125000))⟩,
    ⟨57, false, ((mkRat (266989) 500000))⟩,
    ⟨49, false, ((mkRat (273343) 500000))⟩,
    ⟨57, true, ((mkRat (313631) 1000000))⟩,
    ⟨459, true, ((mkRat (73317) 500000))⟩,
    ⟨345, true, ((mkRat (58557) 200000))⟩,
    ⟨35, false, ((mkRat (604793) 1000000))⟩,
    ⟨678, true, ((mkRat (149693) 1000000))⟩,
    ⟨167, true, ((mkRat (162499) 500000))⟩,
    ⟨467, true, ((mkRat (199239) 500000))⟩,
    ⟨679, true, ((mkRat (26743) 200000))⟩,
    ⟨15, true, ((mkRat (3937) 40000))⟩,
    ⟨345, false, ((mkRat (539971) 1000000))⟩,
    ⟨16, false, ((mkRat (526167) 1000000))⟩,
    ⟨36, true, ((mkRat (140851) 1000000))⟩,
    ⟨46, false, ((mkRat (233931) 500000))⟩,
    ⟨379, true, ((mkRat (26213) 200000))⟩,
    ⟨236, true, ((mkRat (33053) 250000))⟩,
    ⟨12, true, ((mkRat (324109) 1000000))⟩,
    ⟨16, true, ((mkRat (142311) 500000))⟩,
    ⟨17, true, ((mkRat (35131) 50000))⟩,
    ⟨35, true, ((mkRat (40881) 125000))⟩,
    ⟨49, true, ((mkRat (166317) 500000))⟩,
    ⟨78, true, ((mkRat (335693) 1000000))⟩,
    ⟨79, true, ((mkRat (63943) 200000))⟩,
    ⟨235, true, ((mkRat (79553) 250000))⟩,
    ⟨347, true, ((mkRat (63413) 200000))⟩,
    ⟨457, true, ((mkRat (166317) 500000))⟩,
    ⟨15, true, ((mkRat (98517) 1000000))⟩,
    ⟨134, true, ((mkRat (79383) 500000))⟩,
    ⟨489, true, ((mkRat (99523) 1000000))⟩,
    ⟨25, true, ((mkRat (132813) 1000000))⟩,
    ⟨135, true, ((mkRat (44873) 200000))⟩,
    ⟨157, true, ((mkRat (253609) 1000000))⟩,
    ⟨136, true, ((mkRat (19593) 100000))⟩,
    ⟨346, true, ((mkRat (23207) 100000))⟩,
    ⟨56, true, ((mkRat (93269) 1000000))⟩,
    ⟨245, true, ((mkRat (64413) 500000))⟩,
    ⟨137, true, ((mkRat (271421) 1000000))⟩,
    ⟨456, true, ((mkRat (101603) 1000000))⟩,
    ⟨567, true, ((mkRat (127467) 1000000))⟩,
    ⟨16, true, ((mkRat (142393) 500000))⟩,
    ⟨17, true, ((mkRat (10981) 15625))⟩,
    ⟨37, true, ((mkRat (198007) 1000000))⟩,
    ⟨35, true, ((mkRat (4089) 12500))⟩,
    ⟨46, true, ((mkRat (4498) 15625))⟩,
    ⟨57, false, ((mkRat (266853) 500000))⟩,
    ⟨49, false, ((mkRat (4373) 8000))⟩,
    ⟨57, true, ((mkRat (39217) 125000))⟩,
    ⟨459, true, ((mkRat (29353) 200000))⟩,
    ⟨345, true, ((mkRat (73237) 250000))⟩,
    ⟨35, false, ((mkRat (60463) 100000))⟩,
    ⟨678, true, ((mkRat (149857) 1000000))⟩,
    ⟨167, true, ((mkRat (65089) 200000))⟩,
    ⟨467, true, ((mkRat (24911) 62500))⟩,
    ⟨679, true, ((mkRat (133743) 1000000))⟩,
    ⟨15, true, ((mkRat (98543) 1000000))⟩,
    ⟨345, false, ((mkRat (539861) 1000000))⟩,
    ⟨16, false, ((mkRat (105213) 200000))⟩,
    ⟨36, true, ((mkRat (70437) 500000))⟩,
    ⟨46, false, ((mkRat (116941) 250000))⟩,
    ⟨379, true, ((mkRat (131073) 1000000))⟩,
    ⟨236, true, ((mkRat (132243) 1000000))⟩,
    ⟨12, true, ((mkRat (81089) 250000))⟩,
    ⟨16, true, ((mkRat (71203) 250000))⟩,
    ⟨17, true, ((mkRat (703257) 1000000))⟩,
    ⟨35, true, ((mkRat (327143) 1000000))⟩,
    ⟨49, true, ((mkRat (66553) 200000))⟩,
    ⟨78, true, ((mkRat (335857) 1000000))⟩,
    ⟨79, true, ((mkRat (319743) 1000000))⟩,
    ⟨235, true, ((mkRat (318243) 1000000))⟩,
    ⟨347, true, ((mkRat (317073) 1000000))⟩,
    ⟨457, true, ((mkRat (66553) 200000))⟩,
    ⟨15, true, ((mkRat (98589) 1000000))⟩,
    ⟨134, true, ((mkRat (158783) 1000000))⟩,
    ⟨489, true, ((mkRat (6221) 62500))⟩,
    ⟨25, true, ((mkRat (16611) 125000))⟩,
    ⟨135, true, ((mkRat (224507) 1000000))⟩,
    ⟨157, true, ((mkRat (126879) 500000))⟩,
    ⟨136, true, ((mkRat (196169) 1000000))⟩,
    ⟨346, true, ((mkRat (116113) 500000))⟩,
    ⟨56, true, ((mkRat (1458) 15625))⟩,
    ⟨245, true, ((mkRat (128843) 1000000))⟩,
    ⟨137, true, ((mkRat (271563) 1000000))⟩,
    ⟨456, true, ((mkRat (101611) 1000000))⟩,
    ⟨567, true, ((mkRat (25497) 200000))⟩,
    ⟨16, true, ((mkRat (284901) 1000000))⟩,
    ⟨17, true, ((mkRat (351673) 500000))⟩,
    ⟨37, true, ((mkRat (39603) 200000))⟩,
    ⟨35, true, ((mkRat (163593) 500000))⟩,
    ⟨46, true, ((mkRat (287923) 1000000))⟩,
    ⟨57, false, ((mkRat (21343) 40000))⟩,
    ⟨49, false, ((mkRat (546597) 1000000))⟩,
    ⟨57, true, ((mkRat (313797) 1000000))⟩,
    ⟨459, true, ((mkRat (36707) 250000))⟩,
    ⟨345, true, ((mkRat (11721) 40000))⟩,
    ⟨35, false, ((mkRat (604553) 1000000))⟩,
    ⟨678, true, ((mkRat (74967) 500000))⟩,
    ⟨167, true, ((mkRat (325667) 1000000))⟩,
    ⟨467, true, ((mkRat (199311) 500000))⟩,
    ⟨679, true, ((mkRat (133757) 1000000))⟩,
    ⟨15, true, ((mkRat (98603) 1000000))⟩,
    ⟨345, false, ((mkRat (539797) 1000000))⟩,
    ⟨16, false, ((mkRat (526017) 1000000))⟩,
    ⟨36, true, ((mkRat (140887) 1000000))⟩,
    ⟨46, false, ((mkRat (233859) 500000))⟩,
    ⟨379, true, ((mkRat (32769) 250000))⟩,
    ⟨236, true, ((mkRat (66129) 500000))⟩,
    ⟨12, true, ((mkRat (324491) 1000000))⟩,
    ⟨16, true, ((mkRat (56983) 200000))⟩,
    ⟨17, true, ((mkRat (351791) 500000))⟩,
    ⟨35, true, ((mkRat (327199) 1000000))⟩,
    ⟨49, true, ((mkRat (83207) 250000))⟩,
    ⟨78, true, ((mkRat (167967) 500000))⟩,
    ⟨79, true, ((mkRat (319757) 1000000))⟩,
    ⟨235, true, ((mkRat (159129) 500000))⟩,
    ⟨347, true, ((mkRat (79269) 250000))⟩,
    ⟨457, true, ((mkRat (83207) 250000))⟩,
    ⟨15, true, ((mkRat (49313) 500000))⟩,
    ⟨134, true, ((mkRat (158791) 1000000))⟩,
    ⟨489, true, ((mkRat (49771) 500000))⟩,
    ⟨25, true, ((mkRat (13293) 100000))⟩,
    ⟨135, true, ((mkRat (224577) 1000000))⟩,
    ⟨346, true, ((mkRat (232301) 1000000))⟩,
    ⟨56, true, ((mkRat (11667) 125000))⟩,
    ⟨245, true, ((mkRat (32213) 250000))⟩,
    ⟨456, true, ((mkRat (6351) 62500))⟩,
    ⟨567, true, ((mkRat (25499) 200000))⟩,
    ⟨389, true, ((mkRat (66371) 500000))⟩,
    ⟨16, true, ((mkRat (142481) 500000))⟩,
    ⟨17, true, ((mkRat (703629) 1000000))⟩,
    ⟨24, true, ((mkRat (177391) 500000))⟩,
    ⟨37, true, ((mkRat (99009) 500000))⟩,
    ⟨35, true, ((mkRat (327223) 1000000))⟩,
    ⟨46, true, ((mkRat (17997) 62500))⟩,
    ⟨49, false, ((mkRat (546583) 1000000))⟩,
    ⟨57, true, ((mkRat (313831) 1000000))⟩,
    ⟨348, true, ((mkRat (81321) 250000))⟩,
    ⟨458, true, ((mkRat (784) 3125))⟩,
    ⟨345, true, ((mkRat (293061) 1000000))⟩,
    ⟨35, false, ((mkRat (604517) 1000000))⟩,
    ⟨578, true, ((mkRat (164871) 1000000))⟩,
    ⟨467, true, ((mkRat (99661) 250000))⟩,
    ⟨46, false, ((mkRat (29231) 62500))⟩,
    ⟨379, true, ((mkRat (65539) 500000))⟩]
theorem bittt_node_rmpppmmmmmpppStage0Records_eq : bittt_node_rmpppmmmmmpppStage0Records = bittt_node_rmpppmmmmmpppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmmpppStage0Area0_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area1_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area2_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area3_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area4_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area5_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area6_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area7_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area8_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area9_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area10_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area11_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area12_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area13_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area14_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area15_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area16_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area17_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area18_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area19_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area20_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area21_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area22_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area23_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area24_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area25_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area26_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area27_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area28_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area29_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area30_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area31_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area32_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area33_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area34_checked :
    bittt_node_rmpppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records (408,7) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Area_checked :
    bittt_node_rmpppmmmmmpppStage0.area.check .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmmpppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 7)] bittt_node_rmpppmmmmmpppStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmmpppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmpppStage0Area0_checked, bittt_node_rmpppmmmmmpppStage0Area1_checked, bittt_node_rmpppmmmmmpppStage0Area2_checked, bittt_node_rmpppmmmmmpppStage0Area3_checked, bittt_node_rmpppmmmmmpppStage0Area4_checked, bittt_node_rmpppmmmmmpppStage0Area5_checked, bittt_node_rmpppmmmmmpppStage0Area6_checked, bittt_node_rmpppmmmmmpppStage0Area7_checked, bittt_node_rmpppmmmmmpppStage0Area8_checked, bittt_node_rmpppmmmmmpppStage0Area9_checked, bittt_node_rmpppmmmmmpppStage0Area10_checked, bittt_node_rmpppmmmmmpppStage0Area11_checked, bittt_node_rmpppmmmmmpppStage0Area12_checked, bittt_node_rmpppmmmmmpppStage0Area13_checked, bittt_node_rmpppmmmmmpppStage0Area14_checked, bittt_node_rmpppmmmmmpppStage0Area15_checked, bittt_node_rmpppmmmmmpppStage0Area16_checked, bittt_node_rmpppmmmmmpppStage0Area17_checked, bittt_node_rmpppmmmmmpppStage0Area18_checked, bittt_node_rmpppmmmmmpppStage0Area19_checked, bittt_node_rmpppmmmmmpppStage0Area20_checked, bittt_node_rmpppmmmmmpppStage0Area21_checked, bittt_node_rmpppmmmmmpppStage0Area22_checked, bittt_node_rmpppmmmmmpppStage0Area23_checked, bittt_node_rmpppmmmmmpppStage0Area24_checked, bittt_node_rmpppmmmmmpppStage0Area25_checked, bittt_node_rmpppmmmmmpppStage0Area26_checked, bittt_node_rmpppmmmmmpppStage0Area27_checked, bittt_node_rmpppmmmmmpppStage0Area28_checked, bittt_node_rmpppmmmmmpppStage0Area29_checked, bittt_node_rmpppmmmmmpppStage0Area30_checked, bittt_node_rmpppmmmmmpppStage0Area31_checked, bittt_node_rmpppmmmmmpppStage0Area32_checked, bittt_node_rmpppmmmmmpppStage0Area33_checked, bittt_node_rmpppmmmmmpppStage0Area34_checked]

theorem bittt_node_rmpppmmmmmpppStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Factors4_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage0.coordinate.factors (32,1)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Factors_checked : bittt_node_rmpppmmmmmpppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmpppStage0Factors0_checked, bittt_node_rmpppmmmmmpppStage0Factors1_checked, bittt_node_rmpppmmmmmpppStage0Factors2_checked, bittt_node_rmpppmmmmmpppStage0Factors3_checked, bittt_node_rmpppmmmmmpppStage0Factors4_checked]

def bittt_node_rmpppmmmmmpppStage0CutData1 : List Cut := (bittt_node_rmpppmmmmmpppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmmpppStage0CutBox1 : Box := [((mkRat (703629) 1000000), 1), ((mkRat (177391) 500000), (mkRat (917939) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (301213) 1000000)), ((mkRat (63537) 500000), (mkRat (374921) 1000000)), ((mkRat (91611) 250000), (mkRat (702629) 1000000)), ((mkRat (154341) 500000), (mkRat (690509) 1000000)), ((mkRat (227959) 1000000), (mkRat (269477) 500000)), ((mkRat (10801) 12500), 1), ((mkRat (237467) 500000), (mkRat (869181) 1000000)), ((mkRat (150217) 200000), (mkRat (87889) 100000)), ((mkRat (613819) 1000000), 1), ((mkRat (377067) 1000000), (mkRat (210927) 250000)), ((mkRat (246621) 500000), (mkRat (108039) 125000))]
theorem bittt_node_rmpppmmmmmpppStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0CutData1 = some bittt_node_rmpppmmmmmpppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage0CutData2 : List Cut := (bittt_node_rmpppmmmmmpppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmmpppStage0CutBox2 : Box := [((mkRat (703629) 1000000), 1), ((mkRat (177391) 500000), (mkRat (917939) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (301213) 1000000)), ((mkRat (63537) 500000), (mkRat (374921) 1000000)), ((mkRat (91611) 250000), (mkRat (68077) 100000)), ((mkRat (154341) 500000), (mkRat (690509) 1000000)), ((mkRat (227959) 1000000), (mkRat (269477) 500000)), ((mkRat (10801) 12500), 1), ((mkRat (237467) 500000), (mkRat (869181) 1000000)), ((mkRat (150217) 200000), (mkRat (87889) 100000)), ((mkRat (632869) 1000000), 1), ((mkRat (377067) 1000000), (mkRat (199869) 250000)), ((mkRat (246621) 500000), (mkRat (856493) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage0CutBox1 bittt_node_rmpppmmmmmpppStage0CutData2 = some bittt_node_rmpppmmmmmpppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage0CutData3 : List Cut := (bittt_node_rmpppmmmmmpppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmmpppStage0CutBox3 : Box := [((mkRat (703629) 1000000), 1), ((mkRat (177391) 500000), (mkRat (917939) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (301213) 1000000)), ((mkRat (63537) 500000), (mkRat (374921) 1000000)), ((mkRat (187091) 500000), (mkRat (68077) 100000)), ((mkRat (62047) 200000), (mkRat (157509) 250000)), ((mkRat (239603) 1000000), (mkRat (269477) 500000)), ((mkRat (10801) 12500), 1), ((mkRat (237467) 500000), (mkRat (869181) 1000000)), ((mkRat (150217) 200000), (mkRat (87889) 100000)), ((mkRat (632869) 1000000), 1), ((mkRat (378699) 1000000), (mkRat (199869) 250000)), ((mkRat (246621) 500000), (mkRat (856493) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage0CutBox2 bittt_node_rmpppmmmmmpppStage0CutData3 = some bittt_node_rmpppmmmmmpppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage0CutData4 : List Cut := (bittt_node_rmpppmmmmmpppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmmpppStage0CutBox4 : Box := [((mkRat (703629) 1000000), 1), ((mkRat (177391) 500000), (mkRat (917939) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (301213) 1000000)), ((mkRat (63537) 500000), (mkRat (374921) 1000000)), ((mkRat (187091) 500000), (mkRat (128487) 200000)), ((mkRat (62047) 200000), (mkRat (157509) 250000)), ((mkRat (239603) 1000000), (mkRat (529149) 1000000)), ((mkRat (10801) 12500), 1), ((mkRat (237467) 500000), (mkRat (869181) 1000000)), ((mkRat (150217) 200000), (mkRat (87889) 100000)), ((mkRat (632869) 1000000), 1), ((mkRat (378699) 1000000), (mkRat (199869) 250000)), ((mkRat (254881) 500000), (mkRat (856493) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage0CutBox3 bittt_node_rmpppmmmmmpppStage0CutData4 = some bittt_node_rmpppmmmmmpppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage0CutData5 : List Cut := (bittt_node_rmpppmmmmmpppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmmpppStage0CutBox5 : Box := [((mkRat (703629) 1000000), 1), ((mkRat (177391) 500000), (mkRat (917939) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (66733) 250000)), ((mkRat (63537) 500000), (mkRat (10001) 31250)), ((mkRat (187091) 500000), (mkRat (128487) 200000)), ((mkRat (62047) 200000), (mkRat (157509) 250000)), ((mkRat (239603) 1000000), (mkRat (529149) 1000000)), ((mkRat (86759) 100000), 1), ((mkRat (237467) 500000), (mkRat (869181) 1000000)), ((mkRat (47401) 62500), (mkRat (87889) 100000)), ((mkRat (692649) 1000000), 1), ((mkRat (378699) 1000000), (mkRat (199869) 250000)), ((mkRat (254881) 500000), (mkRat (856493) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage0CutBox4 bittt_node_rmpppmmmmmpppStage0CutData5 = some bittt_node_rmpppmmmmmpppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage0CutData6 : List Cut := (bittt_node_rmpppmmmmmpppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmmpppStage0CutBox6 : Box := [((mkRat (703629) 1000000), (mkRat (491047) 500000)), ((mkRat (358273) 1000000), (mkRat (914913) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (66733) 250000)), ((mkRat (63537) 500000), (mkRat (10001) 31250)), ((mkRat (187091) 500000), (mkRat (128487) 200000)), ((mkRat (62047) 200000), (mkRat (157509) 250000)), ((mkRat (239603) 1000000), (mkRat (529149) 1000000)), ((mkRat (86759) 100000), 1), ((mkRat (7598) 15625), (mkRat (869181) 1000000)), ((mkRat (47401) 62500), (mkRat (87889) 100000)), ((mkRat (692649) 1000000), 1), ((mkRat (378699) 1000000), (mkRat (199869) 250000)), ((mkRat (254881) 500000), (mkRat (428129) 500000))]
theorem bittt_node_rmpppmmmmmpppStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage0CutBox5 bittt_node_rmpppmmmmmpppStage0CutData6 = some bittt_node_rmpppmmmmmpppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage0CutData7 : List Cut := (bittt_node_rmpppmmmmmpppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmmpppStage0CutBox7 : Box := [((mkRat (703629) 1000000), (mkRat (491047) 500000)), ((mkRat (358273) 1000000), (mkRat (914913) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (66733) 250000)), ((mkRat (63899) 500000), (mkRat (10001) 31250)), ((mkRat (15039) 40000), (mkRat (128487) 200000)), ((mkRat (62047) 200000), (mkRat (157509) 250000)), ((mkRat (121929) 500000), (mkRat (513461) 1000000)), ((mkRat (86759) 100000), 1), ((mkRat (7598) 15625), (mkRat (869181) 1000000)), ((mkRat (47401) 62500), (mkRat (87889) 100000)), ((mkRat (692649) 1000000), 1), ((mkRat (378699) 1000000), (mkRat (3189) 4000)), ((mkRat (254881) 500000), (mkRat (428129) 500000))]
theorem bittt_node_rmpppmmmmmpppStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage0CutBox6 bittt_node_rmpppmmmmmpppStage0CutData7 = some bittt_node_rmpppmmmmmpppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage0CutData8 : List Cut := (bittt_node_rmpppmmmmmpppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmmpppStage0CutBox8 : Box := [((mkRat (703629) 1000000), (mkRat (491047) 500000)), ((mkRat (358273) 1000000), (mkRat (914913) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (66733) 250000)), ((mkRat (63899) 500000), (mkRat (10001) 31250)), ((mkRat (15039) 40000), (mkRat (128487) 200000)), ((mkRat (31063) 100000), (mkRat (151189) 250000)), ((mkRat (121929) 500000), (mkRat (513461) 1000000)), ((mkRat (86759) 100000), 1), ((mkRat (7598) 15625), (mkRat (869181) 1000000)), ((mkRat (47401) 62500), (mkRat (87889) 100000)), ((mkRat (692649) 1000000), 1), ((mkRat (76047) 200000), (mkRat (387573) 500000)), ((mkRat (128631) 250000), (mkRat (428129) 500000))]
theorem bittt_node_rmpppmmmmmpppStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage0CutBox7 bittt_node_rmpppmmmmmpppStage0CutData8 = some bittt_node_rmpppmmmmmpppStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage0CutData9 : List Cut := (bittt_node_rmpppmmmmmpppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmmpppStage0CutBox9 : Box := [((mkRat (703629) 1000000), (mkRat (491047) 500000)), ((mkRat (358273) 1000000), (mkRat (914913) 1000000)), ((mkRat (101649) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (66733) 250000)), ((mkRat (63899) 500000), (mkRat (305271) 1000000)), ((mkRat (15039) 40000), (mkRat (309993) 500000)), ((mkRat (31063) 100000), (mkRat (151189) 250000)), ((mkRat (121929) 500000), (mkRat (513461) 1000000)), ((mkRat (889627) 1000000), 1), ((mkRat (7598) 15625), (mkRat (869181) 1000000)), ((mkRat (47401) 62500), (mkRat (87889) 100000)), ((mkRat (70473) 100000), 1), ((mkRat (76047) 200000), (mkRat (387573) 500000)), ((mkRat (128631) 250000), (mkRat (428129) 500000))]
theorem bittt_node_rmpppmmmmmpppStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage0CutBox8 bittt_node_rmpppmmmmmpppStage0CutData9 = some bittt_node_rmpppmmmmmpppStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage0CutData10 : List Cut := (bittt_node_rmpppmmmmmpppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmmpppStage0CutBox10 : Box := [((mkRat (703629) 1000000), (mkRat (491047) 500000)), ((mkRat (358273) 1000000), (mkRat (447957) 500000)), ((mkRat (101649) 1000000), (mkRat (91249) 226750)), ((mkRat (18939) 200000), (mkRat (65589) 250000)), ((mkRat (63899) 500000), (mkRat (305271) 1000000)), ((mkRat (15039) 40000), (mkRat (309993) 500000)), ((mkRat (31063) 100000), (mkRat (151189) 250000)), ((mkRat (121929) 500000), (mkRat (513461) 1000000)), ((mkRat (889627) 1000000), 1), ((mkRat (244203) 500000), (mkRat (869181) 1000000)), ((mkRat (759539) 1000000), (mkRat (87889) 100000)), ((mkRat (70473) 100000), 1), ((mkRat (76047) 200000), (mkRat (387573) 500000)), ((mkRat (128631) 250000), (mkRat (428129) 500000))]
theorem bittt_node_rmpppmmmmmpppStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage0CutBox9 bittt_node_rmpppmmmmmpppStage0CutData10 = some bittt_node_rmpppmmmmmpppStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage0CutData11 : List Cut := (bittt_node_rmpppmmmmmpppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmmpppStage0CutBox11 : Box := [((mkRat (703629) 1000000), (mkRat (487401) 500000)), ((mkRat (363339) 1000000), (mkRat (447957) 500000)), ((mkRat (101649) 1000000), (mkRat (91249) 226750)), ((mkRat (18939) 200000), (mkRat (65589) 250000)), ((mkRat (63899) 500000), (mkRat (305271) 1000000)), ((mkRat (15039) 40000), (mkRat (309993) 500000)), ((mkRat (31063) 100000), (mkRat (151189) 250000)), ((mkRat (121929) 500000), (mkRat (484443) 1000000)), ((mkRat (889627) 1000000), 1), ((mkRat (244203) 500000), (mkRat (869181) 1000000)), ((mkRat (759539) 1000000), (mkRat (878833) 1000000)), ((mkRat (70473) 100000), 1), ((mkRat (76047) 200000), (mkRat (387573) 500000)), ((mkRat (128631) 250000), (mkRat (856011) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage0CutBox10 bittt_node_rmpppmmmmmpppStage0CutData11 = some bittt_node_rmpppmmmmmpppStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage0CutData12 : List Cut := (bittt_node_rmpppmmmmmpppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmmpppStage0CutBox12 : Box := [((mkRat (703629) 1000000), (mkRat (487401) 500000)), ((mkRat (363339) 1000000), (mkRat (447957) 500000)), ((mkRat (101649) 1000000), (mkRat (91249) 226750)), ((mkRat (18939) 200000), (mkRat (65589) 250000)), ((mkRat (64301) 500000), (mkRat (305271) 1000000)), ((mkRat (1177) 3125), (mkRat (309993) 500000)), ((mkRat (2489) 8000), (mkRat (594793) 1000000)), ((mkRat (244713) 1000000), (mkRat (484443) 1000000)), ((mkRat (889627) 1000000), 1), ((mkRat (244203) 500000), (mkRat (869181) 1000000)), ((mkRat (759539) 1000000), (mkRat (878833) 1000000)), ((mkRat (70473) 100000), 1), ((mkRat (76047) 200000), (mkRat (387573) 500000)), ((mkRat (128631) 250000), (mkRat (856011) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage0CutBox11 bittt_node_rmpppmmmmmpppStage0CutData12 = some bittt_node_rmpppmmmmmpppStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage0CutData13 : List Cut := (bittt_node_rmpppmmmmmpppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmmpppStage0CutBox13 : Box := [((mkRat (703629) 1000000), (mkRat (487401) 500000)), ((mkRat (363339) 1000000), (mkRat (447957) 500000)), ((mkRat (101649) 1000000), (mkRat (401303) 1000000)), ((mkRat (18939) 200000), (mkRat (65589) 250000)), ((mkRat (64301) 500000), (mkRat (305271) 1000000)), ((mkRat (1177) 3125), (mkRat (309993) 500000)), ((mkRat (2489) 8000), (mkRat (594793) 1000000)), ((mkRat (244713) 1000000), (mkRat (484443) 1000000)), ((mkRat (894369) 1000000), 1), ((mkRat (244203) 500000), (mkRat (869181) 1000000)), ((mkRat (759539) 1000000), (mkRat (878833) 1000000)), ((mkRat (70473) 100000), 1), ((mkRat (7631) 20000), (mkRat (771163) 1000000)), ((mkRat (16119) 31250), (mkRat (856011) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage0Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage0CutBox12 bittt_node_rmpppmmmmmpppStage0CutData13 = some bittt_node_rmpppmmmmmpppStage0CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage0CutData14 : List Cut := (bittt_node_rmpppmmmmmpppStage0.coordinate.updates.drop 65).take 3
def bittt_node_rmpppmmmmmpppStage0CutBox14 : Box := [((mkRat (703629) 1000000), (mkRat (487401) 500000)), ((mkRat (363339) 1000000), (mkRat (447957) 500000)), ((mkRat (101649) 1000000), (mkRat (401303) 1000000)), ((mkRat (18939) 200000), (mkRat (65589) 250000)), ((mkRat (64301) 500000), (mkRat (303069) 1000000)), ((mkRat (1177) 3125), (mkRat (308029) 500000)), ((mkRat (2489) 8000), (mkRat (594793) 1000000)), ((mkRat (244713) 1000000), (mkRat (484443) 1000000)), ((mkRat (894369) 1000000), 1), ((mkRat (244203) 500000), (mkRat (867241) 1000000)), ((mkRat (759539) 1000000), (mkRat (878833) 1000000)), ((mkRat (70473) 100000), 1), ((mkRat (7631) 20000), (mkRat (771163) 1000000)), ((mkRat (16119) 31250), (mkRat (856011) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage0Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage0CutBox13 bittt_node_rmpppmmmmmpppStage0CutData14 = some bittt_node_rmpppmmmmmpppStage0CutBox14 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0.coordinate.updates = some bittt_node_rmpppmmmmmpppStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmmpppStage0CutData1 ++ (bittt_node_rmpppmmmmmpppStage0CutData2 ++ (bittt_node_rmpppmmmmmpppStage0CutData3 ++ (bittt_node_rmpppmmmmmpppStage0CutData4 ++ (bittt_node_rmpppmmmmmpppStage0CutData5 ++ (bittt_node_rmpppmmmmmpppStage0CutData6 ++ (bittt_node_rmpppmmmmmpppStage0CutData7 ++ (bittt_node_rmpppmmmmmpppStage0CutData8 ++ (bittt_node_rmpppmmmmmpppStage0CutData9 ++ (bittt_node_rmpppmmmmmpppStage0CutData10 ++ (bittt_node_rmpppmmmmmpppStage0CutData11 ++ (bittt_node_rmpppmmmmmpppStage0CutData12 ++ (bittt_node_rmpppmmmmmpppStage0CutData13 ++ (bittt_node_rmpppmmmmmpppStage0CutData14)))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmmpppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmmpppStage0CutBox14 = bittt_node_rmpppmmmmmpppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage0Input updates = some bittt_node_rmpppmmmmmpppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage0Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage0Cut13_checked (bittt_node_rmpppmmmmmpppStage0Cut14_checked)))))))))))))))

theorem bittt_node_rmpppmmmmmpppStage0Coordinate_checked :
    bittt_node_rmpppmmmmmpppStage0.coordinate.check .bittt bittt_node_rmpppmmmmmpppStage0Input bittt_node_rmpppmmmmmpppStage0Facts5 bittt_node_rmpppmmmmmpppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmmpppStage0Factors_checked bittt_node_rmpppmmmmmpppStage0Cuts_checked

theorem bittt_node_rmpppmmmmmpppStage0_checked : bittt_node_rmpppmmmmmpppStage0.check .bittt bittt_node_rmpppmmmmmpppStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmmpppStage0Signs_checked bittt_node_rmpppmmmmmpppStage0Area_checked (bittt_node_rmpppmmmmmpppStage0Records_eq ▸ bittt_node_rmpppmmmmmpppStage0Coordinate_checked)

def bittt_node_rmpppmmmmmpppStage1Input : Box := [((mkRat (703629) 1000000), (mkRat (487401) 500000)), ((mkRat (363339) 1000000), (mkRat (447957) 500000)), ((mkRat (101649) 1000000), (mkRat (401303) 1000000)), ((mkRat (18939) 200000), (mkRat (65589) 250000)), ((mkRat (64301) 500000), (mkRat (303069) 1000000)), ((mkRat (1177) 3125), (mkRat (308029) 500000)), ((mkRat (2489) 8000), (mkRat (594793) 1000000)), ((mkRat (244713) 1000000), (mkRat (484443) 1000000)), ((mkRat (894369) 1000000), 1), ((mkRat (244203) 500000), (mkRat (867241) 1000000)), ((mkRat (759539) 1000000), (mkRat (878833) 1000000)), ((mkRat (70473) 100000), 1), ((mkRat (7631) 20000), (mkRat (771163) 1000000)), ((mkRat (16119) 31250), (mkRat (856011) 1000000))]

def bittt_node_rmpppmmmmmpppStage1Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmpppmmmmmpppStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmmpppStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmmpppStage1Facts1 : List SFact := bittt_node_rmpppmmmmmpppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpppStage1Facts0
theorem bittt_node_rmpppmmmmmpppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts0 bittt_node_rmpppmmmmmpppStage1SignData1 = some bittt_node_rmpppmmmmmpppStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmmpppStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmmpppStage1Facts2 : List SFact := bittt_node_rmpppmmmmmpppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpppStage1Facts1
theorem bittt_node_rmpppmmmmmpppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts1 bittt_node_rmpppmmmmmpppStage1SignData2 = some bittt_node_rmpppmmmmmpppStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmmpppStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmmpppStage1Facts3 : List SFact := bittt_node_rmpppmmmmmpppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpppStage1Facts2
theorem bittt_node_rmpppmmmmmpppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts2 bittt_node_rmpppmmmmmpppStage1SignData3 = some bittt_node_rmpppmmmmmpppStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmmpppStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmmpppStage1Facts4 : List SFact := bittt_node_rmpppmmmmmpppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpppStage1Facts3
theorem bittt_node_rmpppmmmmmpppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts3 bittt_node_rmpppmmmmmpppStage1SignData4 = some bittt_node_rmpppmmmmmpppStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmmpppStage1.signs.drop 32).take 8
def bittt_node_rmpppmmmmmpppStage1Facts5 : List SFact := bittt_node_rmpppmmmmmpppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpppStage1Facts4
theorem bittt_node_rmpppmmmmmpppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts4 bittt_node_rmpppmmmmmpppStage1SignData5 = some bittt_node_rmpppmmmmmpppStage1Facts5 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1SignData6 : List SignStep := (bittt_node_rmpppmmmmmpppStage1.signs.drop 40).take 2
def bittt_node_rmpppmmmmmpppStage1Facts6 : List SFact := bittt_node_rmpppmmmmmpppStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpppStage1Facts5
theorem bittt_node_rmpppmmmmmpppStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts5 bittt_node_rmpppmmmmmpppStage1SignData6 = some bittt_node_rmpppmmmmmpppStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts0 bittt_node_rmpppmmmmmpppStage1.signs = some bittt_node_rmpppmmmmmpppStage1Facts6 := by
  let chunks := bittt_node_rmpppmmmmmpppStage1SignData1 ++ (bittt_node_rmpppmmmmmpppStage1SignData2 ++ (bittt_node_rmpppmmmmmpppStage1SignData3 ++ (bittt_node_rmpppmmmmmpppStage1SignData4 ++ (bittt_node_rmpppmmmmmpppStage1SignData5 ++ (bittt_node_rmpppmmmmmpppStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmmpppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts0 steps = some bittt_node_rmpppmmmmmpppStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmmpppStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmmpppStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmmpppStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmmpppStage1Signs4_checked (replaySigns_compose bittt_node_rmpppmmmmmpppStage1Signs5_checked (bittt_node_rmpppmmmmmpppStage1Signs6_checked))))))

theorem bittt_node_rmpppmmmmmpppStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage1.area.seeds (56,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Seeds_checked : bittt_node_rmpppmmmmmpppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmpppStage1Seeds0_checked, bittt_node_rmpppmmmmmpppStage1Seeds1_checked, bittt_node_rmpppmmmmmpppStage1Seeds2_checked, bittt_node_rmpppmmmmmpppStage1Seeds3_checked, bittt_node_rmpppmmmmmpppStage1Seeds4_checked, bittt_node_rmpppmmmmmpppStage1Seeds5_checked, bittt_node_rmpppmmmmmpppStage1Seeds6_checked, bittt_node_rmpppmmmmmpppStage1Seeds7_checked]

def bittt_node_rmpppmmmmmpppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (703629) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (427650003) 3125000000))⟩,
    ⟨27, true, ((mkRat (88728473817) 500000000000))⟩,
    ⟨34, true, ((mkRat (223678937533) 250000000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (352051680601) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (823) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (487401) 500000))⟩,
    ⟨14, false, ((mkRat (31968144189) 125000000000))⟩,
    ⟨16, false, ((mkRat (289902702993) 500000000000))⟩,
    ⟨17, false, ((mkRat (487401) 500000))⟩,
    ⟨18, false, ((mkRat (428344083033) 500000000000))⟩,
    ⟨34, false, ((mkRat (198074869589) 200000000000))⟩,
    ⟨35, false, ((mkRat (301492867651) 500000000000))⟩,
    ⟨46, false, ((mkRat (114323980493) 200000000000))⟩,
    ⟨47, false, ((mkRat (95375039383) 100000000000))⟩,
    ⟨48, false, ((mkRat (16241971853) 20000000000))⟩,
    ⟨57, false, ((mkRat (138312002897) 250000000000))⟩,
    ⟨123, false, ((mkRat (766427446839) 1000000000000))⟩,
    ⟨234, false, ((mkRat (186117160783) 250000000000))⟩,
    ⟨235, false, ((mkRat (486420764649) 1000000000000))⟩,
    ⟨49, false, ((mkRat (581751) 1000000))⟩,
    ⟨15, true, ((mkRat (94877) 1000000))⟩,
    ⟨36, true, ((mkRat (7153) 62500))⟩,
    ⟨135, true, ((mkRat (128079) 1000000))⟩,
    ⟨136, true, ((mkRat (4151) 31250))⟩,
    ⟨37, true, ((mkRat (73311) 500000))⟩,
    ⟨134, true, ((mkRat (78949) 500000))⟩,
    ⟨489, true, ((mkRat (94877) 1000000))⟩,
    ⟨135, true, ((mkRat (45577) 250000))⟩,
    ⟨345, true, ((mkRat (106549) 500000))⟩,
    ⟨136, true, ((mkRat (10747) 62500))⟩,
    ⟨236, true, ((mkRat (1584) 15625))⟩,
    ⟨346, true, ((mkRat (198813) 1000000))⟩,
    ⟨379, true, ((mkRat (104217) 1000000))⟩,
    ⟨167, true, ((mkRat (235257) 1000000))⟩,
    ⟨245, true, ((mkRat (134143) 1000000))⟩,
    ⟨137, true, ((mkRat (246867) 1000000))⟩,
    ⟨456, true, ((mkRat (6831) 62500))⟩,
    ⟨567, true, ((mkRat (119663) 1000000))⟩,
    ⟨16, true, ((mkRat (280877) 1000000))⟩,
    ⟨19, true, ((mkRat (280877) 1000000))⟩,
    ⟨24, true, ((mkRat (363991) 1000000))⟩,
    ⟨37, true, ((mkRat (43993) 200000))⟩,
    ⟨46, true, ((mkRat (4614) 15625))⟩,
    ⟨57, true, ((mkRat (305663) 1000000))⟩,
    ⟨235, true, ((mkRat (17961) 62500))⟩,
    ⟨347, true, ((mkRat (290217) 1000000))⟩,
    ⟨469, true, ((mkRat (125809) 1000000))⟩,
    ⟨345, true, ((mkRat (282777) 1000000))⟩,
    ⟨459, true, ((mkRat (64101) 500000))⟩,
    ⟨36, true, ((mkRat (130509) 1000000))⟩,
    ⟨379, true, ((mkRat (61743) 500000))⟩,
    ⟨467, true, ((mkRat (45579) 125000))⟩,
    ⟨679, true, ((mkRat (126389) 1000000))⟩,
    ⟨15, true, ((mkRat (24369) 250000))⟩,
    ⟨16, false, ((mkRat (532007) 1000000))⟩,
    ⟨36, true, ((mkRat (38837) 250000))⟩,
    ⟨46, false, ((mkRat (496119) 1000000))⟩,
    ⟨379, true, ((mkRat (65209) 500000))⟩,
    ⟨236, true, ((mkRat (62837) 500000))⟩,
    ⟨46, true, ((mkRat (298093) 1000000))⟩,
    ⟨47, true, ((mkRat (411711) 500000))⟩,
    ⟨12, true, ((mkRat (81831) 250000))⟩,
    ⟨35, true, ((mkRat (85337) 250000))⟩,
    ⟨49, true, ((mkRat (157101) 500000))⟩,
    ⟨79, true, ((mkRat (312389) 1000000))⟩,
    ⟨235, true, ((mkRat (155837) 500000))⟩,
    ⟨347, true, ((mkRat (158209) 500000))⟩,
    ⟨457, true, ((mkRat (157101) 500000))⟩,
    ⟨15, true, ((mkRat (98127) 1000000))⟩,
    ⟨36, true, ((mkRat (155993) 1000000))⟩,
    ⟨137, true, ((mkRat (129937) 500000))⟩,
    ⟨489, true, ((mkRat (98309) 1000000))⟩,
    ⟨135, true, ((mkRat (43477) 200000))⟩,
    ⟨136, true, ((mkRat (190177) 1000000))⟩,
    ⟨346, true, ((mkRat (57351) 250000))⟩,
    ⟨56, true, ((mkRat (50033) 500000))⟩,
    ⟨157, true, ((mkRat (46549) 200000))⟩,
    ⟨245, true, ((mkRat (6863) 50000))⟩,
    ⟨456, true, ((mkRat (2761) 25000))⟩,
    ⟨567, true, ((mkRat (133821) 1000000))⟩,
    ⟨24, true, ((mkRat (91777) 250000))⟩,
    ⟨37, true, ((mkRat (257383) 1000000))⟩,
    ⟨35, true, ((mkRat (349059) 1000000))⟩,
    ⟨46, true, ((mkRat (151753) 500000))⟩,
    ⟨57, false, ((mkRat (546549) 1000000))⟩,
    ⟨49, false, ((mkRat (274181) 500000))⟩,
    ⟨57, true, ((mkRat (326887) 1000000))⟩,
    ⟨459, true, ((mkRat (17791) 125000))⟩,
    ⟨345, true, ((mkRat (299889) 1000000))⟩,
    ⟨35, false, ((mkRat (298743) 500000))⟩,
    ⟨167, true, ((mkRat (309083) 1000000))⟩,
    ⟨467, true, ((mkRat (196917) 500000))⟩,
    ⟨679, true, ((mkRat (26683) 200000))⟩,
    ⟨15, true, ((mkRat (49773) 500000))⟩,
    ⟨25, true, ((mkRat (229) 1600))⟩,
    ⟨345, false, ((mkRat (52351) 100000))⟩,
    ⟨16, false, ((mkRat (502161) 1000000))⟩,
    ⟨36, true, ((mkRat (42287) 250000))⟩,
    ⟨46, false, ((mkRat (466917) 1000000))⟩,
    ⟨379, true, ((mkRat (34621) 250000))⟩,
    ⟨236, true, ((mkRat (130209) 1000000))⟩,
    ⟨12, true, ((mkRat (335671) 1000000))⟩,
    ⟨16, true, ((mkRat (73153) 250000))⟩,
    ⟨17, true, ((mkRat (138939) 200000))⟩,
    ⟨35, true, ((mkRat (181107) 500000))⟩,
    ⟨49, true, ((mkRat (41041) 125000))⟩,
    ⟨79, true, ((mkRat (63883) 200000))⟩,
    ⟨235, true, ((mkRat (316209) 1000000))⟩,
    ⟨347, true, ((mkRat (81121) 250000))⟩,
    ⟨457, true, ((mkRat (41041) 125000))⟩,
    ⟨134, true, ((mkRat (20939) 125000))⟩,
    ⟨489, true, ((mkRat (49843) 500000))⟩,
    ⟨15, true, ((mkRat (25741) 250000))⟩,
    ⟨25, true, ((mkRat (151143) 1000000))⟩,
    ⟨135, true, ((mkRat (234611) 1000000))⟩,
    ⟨136, true, ((mkRat (8077) 40000))⟩,
    ⟨346, true, ((mkRat (243149) 1000000))⟩,
    ⟨56, true, ((mkRat (105207) 1000000))⟩,
    ⟨157, true, ((mkRat (50593) 200000))⟩,
    ⟨245, true, ((mkRat (141499) 1000000))⟩,
    ⟨137, true, ((mkRat (280801) 1000000))⟩,
    ⟨456, true, ((mkRat (112311) 1000000))⟩,
    ⟨567, true, ((mkRat (7049) 50000))⟩,
    ⟨16, true, ((mkRat (301171) 1000000))⟩,
    ⟨17, true, ((mkRat (351627) 500000))⟩,
    ⟨24, true, ((mkRat (192821) 500000))⟩,
    ⟨37, true, ((mkRat (265449) 1000000))⟩,
    ⟨35, true, ((mkRat (73471) 200000))⟩,
    ⟨46, true, ((mkRat (155259) 500000))⟩,
    ⟨57, false, ((mkRat (532423) 1000000))⟩,
    ⟨49, false, ((mkRat (67667) 125000))⟩,
    ⟨57, true, ((mkRat (339187) 1000000))⟩,
    ⟨459, true, ((mkRat (149637) 1000000))⟩,
    ⟨345, true, ((mkRat (158849) 500000))⟩,
    ⟨35, false, ((mkRat (579677) 1000000))⟩,
    ⟨167, true, ((mkRat (165129) 500000))⟩,
    ⟨467, true, ((mkRat (101413) 250000))⟩,
    ⟨679, true, ((mkRat (137579) 1000000))⟩,
    ⟨25, true, ((mkRat (154451) 1000000))⟩,
    ⟨345, false, ((mkRat (7968) 15625))⟩,
    ⟨16, false, ((mkRat (245041) 500000))⟩,
    ⟨36, true, ((mkRat (173667) 1000000))⟩,
    ⟨46, false, ((mkRat (455099) 1000000))⟩,
    ⟨379, true, ((mkRat (140677) 1000000))⟩,
    ⟨236, true, ((mkRat (32997) 250000))⟩,
    ⟨12, true, ((mkRat (70083) 200000))⟩,
    ⟨13, true, ((mkRat (70493) 100000))⟩,
    ⟨17, true, ((mkRat (724429) 1000000))⟩,
    ⟨24, true, ((mkRat (7779) 20000))⟩,
    ⟨35, true, ((mkRat (185937) 500000))⟩,
    ⟨49, true, ((mkRat (335637) 1000000))⟩,
    ⟨79, true, ((mkRat (323579) 1000000))⟩,
    ⟨235, true, ((mkRat (79497) 250000))⟩,
    ⟨347, true, ((mkRat (326677) 1000000))⟩,
    ⟨457, true, ((mkRat (335637) 1000000))⟩,
    ⟨27, true, ((mkRat (45393) 250000))⟩,
    ⟨134, true, ((mkRat (84843) 500000))⟩,
    ⟨489, true, ((mkRat (100399) 1000000))⟩,
    ⟨15, true, ((mkRat (27651) 250000))⟩,
    ⟨25, true, ((mkRat (161177) 1000000))⟩,
    ⟨135, true, ((mkRat (7597) 31250))⟩,
    ⟨157, true, ((mkRat (52913) 200000))⟩,
    ⟨136, true, ((mkRat (26921) 125000))⟩,
    ⟨236, true, ((mkRat (66813) 500000))⟩,
    ⟨346, true, ((mkRat (255317) 1000000))⟩,
    ⟨56, true, ((mkRat (108717) 1000000))⟩,
    ⟨245, true, ((mkRat (143753) 1000000))⟩,
    ⟨137, true, ((mkRat (291163) 1000000))⟩,
    ⟨456, true, ((mkRat (28289) 250000))⟩,
    ⟨567, true, ((mkRat (17939) 125000))⟩,
    ⟨16, true, ((mkRat (312321) 1000000))⟩,
    ⟨17, true, ((mkRat (735579) 1000000))⟩,
    ⟨24, true, ((mkRat (39793) 100000))⟩,
    ⟨37, true, ((mkRat (133821) 500000))⟩,
    ⟨35, true, ((mkRat (46923) 125000))⟩,
    ⟨46, true, ((mkRat (314873) 1000000))⟩,
    ⟨49, false, ((mkRat (134293) 250000))⟩,
    ⟨57, true, ((mkRat (345229) 1000000))⟩,
    ⟨235, true, ((mkRat (159813) 500000))⟩,
    ⟨459, true, ((mkRat (15351) 100000))⟩,
    ⟨345, true, ((mkRat (81649) 250000))⟩,
    ⟨35, false, ((mkRat (570779) 1000000))⟩,
    ⟨57, false, ((mkRat (524539) 1000000))⟩,
    ⟨167, true, ((mkRat (2771) 8000))⟩,
    ⟨467, true, ((mkRat (20517) 50000))⟩,
    ⟨679, true, ((mkRat (2793) 20000))⟩,
    ⟨25, true, ((mkRat (161743) 1000000))⟩,
    ⟨345, false, ((mkRat (62933) 125000))⟩,
    ⟨16, false, ((mkRat (48529) 100000))⟩,
    ⟨36, true, ((mkRat (175603) 1000000))⟩,
    ⟨46, false, ((mkRat (450411) 1000000))⟩,
    ⟨379, true, ((mkRat (141351) 1000000))⟩,
    ⟨12, true, ((mkRat (365347) 1000000))⟩,
    ⟨13, true, ((mkRat (182273) 250000))⟩,
    ⟨17, true, ((mkRat (46981) 62500))⟩,
    ⟨24, true, ((mkRat (12453) 31250))⟩,
    ⟨35, true, ((mkRat (9433) 25000))⟩,
    ⟨49, true, ((mkRat (33951) 100000))⟩,
    ⟨79, true, ((mkRat (6513) 20000))⟩,
    ⟨347, true, ((mkRat (327351) 1000000))⟩,
    ⟨457, true, ((mkRat (33951) 100000))⟩,
    ⟨27, true, ((mkRat (185013) 1000000))⟩,
    ⟨134, true, ((mkRat (85501) 500000))⟩,
    ⟨489, true, ((mkRat (100777) 1000000))⟩,
    ⟨15, true, ((mkRat (28651) 250000))⟩,
    ⟨25, true, ((mkRat (20847) 125000))⟩,
    ⟨135, true, ((mkRat (24841) 100000))⟩,
    ⟨157, true, ((mkRat (271169) 1000000))⟩,
    ⟨136, true, ((mkRat (224769) 1000000))⟩,
    ⟨236, true, ((mkRat (34231) 250000))⟩,
    ⟨346, true, ((mkRat (261633) 1000000))⟩,
    ⟨56, true, ((mkRat (1741) 15625))⟩,
    ⟨245, true, ((mkRat (145109) 1000000))⟩,
    ⟨137, true, ((mkRat (302703) 1000000))⟩,
    ⟨456, true, ((mkRat (56889) 500000))⟩,
    ⟨567, true, ((mkRat (144899) 1000000))⟩,
    ⟨12, true, ((mkRat (18719) 50000))⟩,
    ⟨16, true, ((mkRat (79757) 250000))⟩,
    ⟨17, true, ((mkRat (758403) 1000000))⟩,
    ⟨24, true, ((mkRat (80977) 200000))⟩,
    ⟨37, true, ((mkRat (67079) 250000))⟩,
    ⟨35, true, ((mkRat (380027) 1000000))⟩,
    ⟨46, true, ((mkRat (159101) 500000))⟩,
    ⟨49, false, ((mkRat (535101) 1000000))⟩,
    ⟨57, true, ((mkRat (349323) 1000000))⟩,
    ⟨123, true, ((mkRat (454693) 1000000))⟩,
    ⟨235, true, ((mkRat (80731) 250000))⟩,
    ⟨459, true, ((mkRat (77909) 500000))⟩,
    ⟨345, true, ((mkRat (41387) 125000))⟩,
    ⟨35, false, ((mkRat (566279) 1000000))⟩,
    ⟨57, false, ((mkRat (260071) 500000))⟩,
    ⟨167, true, ((mkRat (22337) 62500))⟩,
    ⟨467, true, ((mkRat (412591) 1000000))⟩,
    ⟨679, true, ((mkRat (140721) 1000000))⟩,
    ⟨135, false, ((mkRat (53821) 125000))⟩,
    ⟨345, false, ((mkRat (499147) 1000000))⟩,
    ⟨16, false, ((mkRat (48299) 100000))⟩,
    ⟨36, true, ((mkRat (88381) 500000))⟩,
    ⟨46, false, ((mkRat (2801) 6250))⟩,
    ⟨379, true, ((mkRat (141593) 1000000))⟩,
    ⟨13, true, ((mkRat (743041) 1000000))⟩,
    ⟨17, true, ((mkRat (38471) 50000))⟩,
    ⟨35, true, ((mkRat (190593) 500000))⟩,
    ⟨47, true, ((mkRat (823793) 1000000))⟩,
    ⟨49, true, ((mkRat (170909) 500000))⟩,
    ⟨79, true, ((mkRat (326721) 1000000))⟩,
    ⟨347, true, ((mkRat (327593) 1000000))⟩,
    ⟨457, true, ((mkRat (170909) 500000))⟩,
    ⟨27, true, ((mkRat (3741) 20000))⟩,
    ⟨124, true, ((mkRat (67573) 500000))⟩,
    ⟨134, true, ((mkRat (171663) 1000000))⟩,
    ⟨489, true, ((mkRat (50501) 500000))⟩,
    ⟨15, true, ((mkRat (14663) 125000))⟩,
    ⟨25, true, ((mkRat (85491) 500000))⟩,
    ⟨245, true, ((mkRat (147079) 1000000))⟩,
    ⟨135, true, ((mkRat (31451) 125000))⟩,
    ⟨157, true, ((mkRat (137591) 500000))⟩,
    ⟨136, true, ((mkRat (230531) 1000000))⟩,
    ⟨236, true, ((mkRat (34789) 250000))⟩,
    ⟨346, true, ((mkRat (265183) 1000000))⟩,
    ⟨56, true, ((mkRat (11313) 100000))⟩,
    ⟨137, true, ((mkRat (309497) 1000000))⟩,
    ⟨456, true, ((mkRat (57077) 500000))⟩,
    ⟨567, true, ((mkRat (29141) 200000))⟩,
    ⟨12, true, ((mkRat (190643) 500000))⟩,
    ⟨16, true, ((mkRat (161717) 500000))⟩,
    ⟨17, true, ((mkRat (386913) 500000))⟩,
    ⟨24, true, ((mkRat (411061) 1000000))⟩,
    ⟨37, true, ((mkRat (134279) 500000))⟩,
    ⟨35, true, ((mkRat (95723) 250000))⟩,
    ⟨46, true, ((mkRat (80071) 250000))⟩,
    ⟨47, true, ((mkRat (6607) 8000))⟩,
    ⟨49, false, ((mkRat (53403) 100000))⟩,
    ⟨57, true, ((mkRat (70367) 200000))⟩,
    ⟨123, true, ((mkRat (462687) 1000000))⟩,
    ⟨235, true, ((mkRat (81289) 250000))⟩,
    ⟨459, true, ((mkRat (78611) 500000))⟩,
    ⟨345, true, ((mkRat (417) 1250))⟩,
    ⟨35, false, ((mkRat (22551) 40000))⟩,
    ⟨57, false, ((mkRat (129427) 250000))⟩,
    ⟨167, true, ((mkRat (364323) 1000000))⟩,
    ⟨467, true, ((mkRat (414249) 1000000))⟩,
    ⟨679, true, ((mkRat (28261) 200000))⟩,
    ⟨135, false, ((mkRat (106661) 250000))⟩,
    ⟨345, false, ((mkRat (99303) 200000))⟩,
    ⟨16, false, ((mkRat (96259) 200000))⟩,
    ⟨36, true, ((mkRat (177429) 1000000))⟩,
    ⟨46, false, ((mkRat (223251) 500000))⟩,
    ⟨379, true, ((mkRat (141699) 1000000))⟩,
    ⟨13, true, ((mkRat (187951) 250000))⟩,
    ⟨17, true, ((mkRat (780757) 1000000))⟩,
    ⟨35, true, ((mkRat (383559) 1000000))⟩,
    ⟨47, true, ((mkRat (827533) 1000000))⟩,
    ⟨49, true, ((mkRat (171611) 500000))⟩,
    ⟨79, true, ((mkRat (65461) 200000))⟩,
    ⟨347, true, ((mkRat (327699) 1000000))⟩,
    ⟨457, true, ((mkRat (171611) 500000))⟩,
    ⟨27, true, ((mkRat (7567) 40000))⟩,
    ⟨124, true, ((mkRat (5531) 40000))⟩,
    ⟨134, true, ((mkRat (21501) 125000))⟩,
    ⟨489, true, ((mkRat (101139) 1000000))⟩,
    ⟨15, true, ((mkRat (11897) 100000))⟩,
    ⟨25, true, ((mkRat (87261) 500000))⟩,
    ⟨245, true, ((mkRat (148639) 1000000))⟩,
    ⟨135, true, ((mkRat (253743) 1000000))⟩,
    ⟨157, true, ((mkRat (139297) 500000))⟩,
    ⟨136, true, ((mkRat (117039) 500000))⟩,
    ⟨236, true, ((mkRat (35159) 250000))⟩,
    ⟨346, true, ((mkRat (1339) 5000))⟩,
    ⟨56, true, ((mkRat (114337) 1000000))⟩,
    ⟨137, true, ((mkRat (15683) 50000))⟩,
    ⟨456, true, ((mkRat (114407) 1000000))⟩,
    ⟨567, true, ((mkRat (36641) 250000))⟩,
    ⟨12, true, ((mkRat (96623) 250000))⟩,
    ⟨16, true, ((mkRat (326307) 1000000))⟩,
    ⟨17, true, ((mkRat (78363) 100000))⟩,
    ⟨24, true, ((mkRat (416161) 1000000))⟩,
    ⟨37, true, ((mkRat (33583) 125000))⟩,
    ⟨35, true, ((mkRat (192383) 500000))⟩,
    ⟨46, true, ((mkRat (20109) 62500))⟩,
    ⟨47, true, ((mkRat (828993) 1000000))⟩,
    ⟨49, false, ((mkRat (266723) 500000))⟩,
    ⟨57, true, ((mkRat (353901) 1000000))⟩,
    ⟨123, true, ((mkRat (233857) 500000))⟩,
    ⟨235, true, ((mkRat (81659) 250000))⟩,
    ⟨459, true, ((mkRat (158133) 1000000))⟩,
    ⟨345, true, ((mkRat (167667) 500000))⟩,
    ⟨35, false, ((mkRat (562041) 1000000))⟩,
    ⟨57, false, ((mkRat (129007) 250000))⟩,
    ⟨167, true, ((mkRat (73859) 200000))⟩,
    ⟨467, true, ((mkRat (415547) 1000000))⟩,
    ⟨679, true, ((mkRat (35419) 250000))⟩,
    ⟨135, false, ((mkRat (423627) 1000000))⟩,
    ⟨345, false, ((mkRat (494359) 1000000))⟩,
    ⟨16, false, ((mkRat (14999) 31250))⟩,
    ⟨36, true, ((mkRat (44469) 250000))⟩,
    ⟨46, false, ((mkRat (111301) 250000))⟩,
    ⟨379, true, ((mkRat (70877) 500000))⟩,
    ⟨13, true, ((mkRat (757479) 1000000))⟩,
    ⟨17, true, ((mkRat (394301) 500000))⟩,
    ⟨35, true, ((mkRat (385213) 1000000))⟩,
    ⟨47, true, ((mkRat (830291) 1000000))⟩,
    ⟨49, true, ((mkRat (344133) 1000000))⟩,
    ⟨79, true, ((mkRat (81919) 250000))⟩,
    ⟨347, true, ((mkRat (163877) 500000))⟩,
    ⟨457, true, ((mkRat (344133) 1000000))⟩,
    ⟨27, true, ((mkRat (190861) 1000000))⟩,
    ⟨124, true, ((mkRat (140439) 1000000))⟩,
    ⟨134, true, ((mkRat (43049) 250000))⟩,
    ⟨489, true, ((mkRat (25307) 250000))⟩,
    ⟨15, true, ((mkRat (120201) 1000000))⟩,
    ⟨25, true, ((mkRat (177269) 1000000))⟩,
    ⟨245, true, ((mkRat (149729) 1000000))⟩,
    ⟨135, true, ((mkRat (31903) 125000))⟩,
    ⟨157, true, ((mkRat (281201) 1000000))⟩,
    ⟨136, true, ((mkRat (11827) 50000))⟩,
    ⟨236, true, ((mkRat (35421) 250000))⟩,
    ⟨346, true, ((mkRat (67409) 250000))⟩,
    ⟨56, true, ((mkRat (14403) 125000))⟩,
    ⟨137, true, ((mkRat (316379) 1000000))⟩,
    ⟨456, true, ((mkRat (57293) 500000))⟩,
    ⟨567, true, ((mkRat (9199) 62500))⟩,
    ⟨12, true, ((mkRat (39047) 100000))⟩,
    ⟨16, true, ((mkRat (13137) 40000))⟩,
    ⟨17, true, ((mkRat (2471) 3125))⟩,
    ⟨24, true, ((mkRat (209999) 500000))⟩,
    ⟨37, true, ((mkRat (268719) 1000000))⟩,
    ⟨35, true, ((mkRat (3861) 10000))⟩,
    ⟨46, true, ((mkRat (32281) 100000))⟩,
    ⟨47, true, ((mkRat (831357) 1000000))⟩,
    ⟨49, false, ((mkRat (21323) 40000))⟩,
    ⟨57, true, ((mkRat (22213) 62500))⟩,
    ⟨123, true, ((mkRat (58903) 125000))⟩,
    ⟨235, true, ((mkRat (81921) 250000))⟩,
    ⟨459, true, ((mkRat (158751) 1000000))⟩,
    ⟨345, true, ((mkRat (67319) 200000))⟩,
    ⟨35, false, ((mkRat (28039) 50000))⟩,
    ⟨57, false, ((mkRat (514809) 1000000))⟩,
    ⟨167, true, ((mkRat (372927) 1000000))⟩,
    ⟨467, true, ((mkRat (416467) 1000000))⟩,
    ⟨679, true, ((mkRat (8871) 62500))⟩,
    ⟨135, false, ((mkRat (421479) 1000000))⟩,
    ⟨345, false, ((mkRat (492789) 1000000))⟩,
    ⟨16, false, ((mkRat (119757) 250000))⟩,
    ⟨36, true, ((mkRat (35639) 200000))⟩,
    ⟨46, false, ((mkRat (111071) 250000))⟩,
    ⟨379, true, ((mkRat (70893) 500000))⟩,
    ⟨13, true, ((mkRat (30461) 40000))⟩,
    ⟨17, true, ((mkRat (49647) 62500))⟩,
    ⟨35, true, ((mkRat (386419) 1000000))⟩,
    ⟨47, true, ((mkRat (832277) 1000000))⟩,
    ⟨49, true, ((mkRat (344751) 1000000))⟩,
    ⟨79, true, ((mkRat (5124) 15625))⟩,
    ⟨347, true, ((mkRat (163893) 500000))⟩,
    ⟨457, true, ((mkRat (344751) 1000000))⟩,
    ⟨27, true, ((mkRat (12007) 62500))⟩,
    ⟨124, true, ((mkRat (141971) 1000000))⟩,
    ⟨134, true, ((mkRat (43079) 250000))⟩,
    ⟨489, true, ((mkRat (12661) 125000))⟩,
    ⟨15, true, ((mkRat (121091) 1000000))⟩,
    ⟨25, true, ((mkRat (717) 4000))⟩,
    ⟨245, true, ((mkRat (15051) 100000))⟩,
    ⟨135, true, ((mkRat (64067) 250000))⟩,
    ⟨157, true, ((mkRat (283089) 1000000))⟩,
    ⟨136, true, ((mkRat (238337) 1000000))⟩,
    ⟨236, true, ((mkRat (35611) 250000))⟩,
    ⟨346, true, ((mkRat (270967) 1000000))⟩,
    ⟨56, true, ((mkRat (28973) 250000))⟩,
    ⟨137, true, ((mkRat (159159) 500000))⟩,
    ⟨456, true, ((mkRat (57359) 500000))⟩,
    ⟨567, true, ((mkRat (147637) 1000000))⟩,
    ⟨389, true, ((mkRat (147743) 1000000))⟩,
    ⟨12, true, ((mkRat (393341) 1000000))⟩,
    ⟨16, true, ((mkRat (329983) 1000000))⟩,
    ⟨17, true, ((mkRat (79591) 100000))⟩,
    ⟨24, true, ((mkRat (10569) 25000))⟩,
    ⟨37, true, ((mkRat (268751) 1000000))⟩,
    ⟨35, true, ((mkRat (387087) 1000000))⟩,
    ⟨46, true, ((mkRat (32361) 100000))⟩,
    ⟨47, true, ((mkRat (833077) 1000000))⟩,
    ⟨49, false, ((mkRat (106563) 200000))⟩,
    ⟨57, true, ((mkRat (356529) 1000000))⟩,
    ⟨123, true, ((mkRat (473781) 1000000))⟩,
    ⟨235, true, ((mkRat (82111) 250000))⟩,
    ⟨348, true, ((mkRat (342031) 1000000))⟩,
    ⟨458, true, ((mkRat (281933) 1000000))⟩,
    ⟨459, true, ((mkRat (159183) 1000000))⟩,
    ⟨345, true, ((mkRat (168751) 500000))⟩,
    ⟨35, false, ((mkRat (559873) 1000000))⟩,
    ⟨57, false, ((mkRat (128483) 250000))⟩,
    ⟨167, true, ((mkRat (75113) 200000))⟩,
    ⟨467, true, ((mkRat (417119) 1000000))⟩,
    ⟨468, true, ((mkRat (362821) 1000000))⟩,
    ⟨679, true, ((mkRat (142123) 1000000))⟩,
    ⟨135, false, ((mkRat (419897) 1000000))⟩,
    ⟨345, false, ((mkRat (245811) 500000))⟩,
    ⟨16, false, ((mkRat (239181) 500000))⟩,
    ⟨36, true, ((mkRat (178431) 1000000))⟩,
    ⟨46, false, ((mkRat (27727) 62500))⟩,
    ⟨379, true, ((mkRat (141807) 1000000))⟩,
    ⟨17, true, ((mkRat (199637) 250000))⟩,
    ⟨35, true, ((mkRat (387323) 1000000))⟩,
    ⟨47, true, ((mkRat (833729) 1000000))⟩,
    ⟨49, true, ((mkRat (345183) 1000000))⟩,
    ⟨79, true, ((mkRat (328123) 1000000))⟩,
    ⟨347, true, ((mkRat (327807) 1000000))⟩,
    ⟨457, true, ((mkRat (345183) 1000000))⟩,
    ⟨27, true, ((mkRat (193011) 1000000))⟩,
    ⟨124, true, ((mkRat (143099) 1000000))⟩,
    ⟨134, true, ((mkRat (431) 2500))⟩,
    ⟨15, true, ((mkRat (121747) 1000000))⟩,
    ⟨25, true, ((mkRat (18071) 100000))⟩,
    ⟨678, true, ((mkRat (163501) 1000000))⟩,
    ⟨245, true, ((mkRat (15109) 100000))⟩,
    ⟨135, true, ((mkRat (257021) 1000000))⟩,
    ⟨136, true, ((mkRat (119823) 500000))⟩,
    ⟨236, true, ((mkRat (142993) 1000000))⟩,
    ⟨346, true, ((mkRat (67983) 250000))⟩,
    ⟨56, true, ((mkRat (58189) 500000))⟩,
    ⟨456, true, ((mkRat (57407) 500000))⟩,
    ⟨567, true, ((mkRat (73983) 500000))⟩,
    ⟨13, true, ((mkRat (766091) 1000000))⟩,
    ⟨16, true, ((mkRat (2649) 8000))⟩,
    ⟨17, true, ((mkRat (79969) 100000))⟩,
    ⟨24, true, ((mkRat (531) 1250))⟩,
    ⟨35, true, ((mkRat (387809) 1000000))⟩,
    ⟨46, true, ((mkRat (10131) 31250))⟩,
    ⟨47, true, ((mkRat (834311) 1000000))⟩,
    ⟨49, false, ((mkRat (133157) 250000))⟩,
    ⟨57, true, ((mkRat (11167) 31250))⟩,
    ⟨78, true, ((mkRat (349501) 1000000))⟩,
    ⟨123, true, ((mkRat (475639) 1000000))⟩,
    ⟨345, true, ((mkRat (338159) 1000000))⟩,
    ⟨35, false, ((mkRat (34951) 62500))⟩,
    ⟨467, true, ((mkRat (26099) 62500))⟩,
    ⟨46, false, ((mkRat (443167) 1000000))⟩]
theorem bittt_node_rmpppmmmmmpppStage1Records_eq : bittt_node_rmpppmmmmmpppStage1Records = bittt_node_rmpppmmmmmpppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmmpppStage1Area0_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area1_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area2_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area3_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area4_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area5_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area6_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area7_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area8_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area9_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area10_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area11_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area12_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area13_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area14_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area15_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area16_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area17_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area18_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area19_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area20_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area21_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area22_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area23_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area24_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area25_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area26_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area27_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area28_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area29_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area30_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area31_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area32_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area33_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area34_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area35_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area36_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area37_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area38_checked :
    bittt_node_rmpppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records (456,1) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Area_checked :
    bittt_node_rmpppmmmmmpppStage1.area.check .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmmpppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 1)] bittt_node_rmpppmmmmmpppStage1Records_eq (by decide +kernel) bittt_node_rmpppmmmmmpppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmpppStage1Area0_checked, bittt_node_rmpppmmmmmpppStage1Area1_checked, bittt_node_rmpppmmmmmpppStage1Area2_checked, bittt_node_rmpppmmmmmpppStage1Area3_checked, bittt_node_rmpppmmmmmpppStage1Area4_checked, bittt_node_rmpppmmmmmpppStage1Area5_checked, bittt_node_rmpppmmmmmpppStage1Area6_checked, bittt_node_rmpppmmmmmpppStage1Area7_checked, bittt_node_rmpppmmmmmpppStage1Area8_checked, bittt_node_rmpppmmmmmpppStage1Area9_checked, bittt_node_rmpppmmmmmpppStage1Area10_checked, bittt_node_rmpppmmmmmpppStage1Area11_checked, bittt_node_rmpppmmmmmpppStage1Area12_checked, bittt_node_rmpppmmmmmpppStage1Area13_checked, bittt_node_rmpppmmmmmpppStage1Area14_checked, bittt_node_rmpppmmmmmpppStage1Area15_checked, bittt_node_rmpppmmmmmpppStage1Area16_checked, bittt_node_rmpppmmmmmpppStage1Area17_checked, bittt_node_rmpppmmmmmpppStage1Area18_checked, bittt_node_rmpppmmmmmpppStage1Area19_checked, bittt_node_rmpppmmmmmpppStage1Area20_checked, bittt_node_rmpppmmmmmpppStage1Area21_checked, bittt_node_rmpppmmmmmpppStage1Area22_checked, bittt_node_rmpppmmmmmpppStage1Area23_checked, bittt_node_rmpppmmmmmpppStage1Area24_checked, bittt_node_rmpppmmmmmpppStage1Area25_checked, bittt_node_rmpppmmmmmpppStage1Area26_checked, bittt_node_rmpppmmmmmpppStage1Area27_checked, bittt_node_rmpppmmmmmpppStage1Area28_checked, bittt_node_rmpppmmmmmpppStage1Area29_checked, bittt_node_rmpppmmmmmpppStage1Area30_checked, bittt_node_rmpppmmmmmpppStage1Area31_checked, bittt_node_rmpppmmmmmpppStage1Area32_checked, bittt_node_rmpppmmmmmpppStage1Area33_checked, bittt_node_rmpppmmmmmpppStage1Area34_checked, bittt_node_rmpppmmmmmpppStage1Area35_checked, bittt_node_rmpppmmmmmpppStage1Area36_checked, bittt_node_rmpppmmmmmpppStage1Area37_checked, bittt_node_rmpppmmmmmpppStage1Area38_checked]

theorem bittt_node_rmpppmmmmmpppStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Factors2_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Factors3_checked :
    (listSlice bittt_node_rmpppmmmmmpppStage1.coordinate.factors (24,4)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Factors_checked : bittt_node_rmpppmmmmmpppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmpppStage1Factors0_checked, bittt_node_rmpppmmmmmpppStage1Factors1_checked, bittt_node_rmpppmmmmmpppStage1Factors2_checked, bittt_node_rmpppmmmmmpppStage1Factors3_checked]

def bittt_node_rmpppmmmmmpppStage1CutData1 : List Cut := (bittt_node_rmpppmmmmmpppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmmpppStage1CutBox1 : Box := [((mkRat (766091) 1000000), (mkRat (487401) 500000)), ((mkRat (531) 1250), (mkRat (447957) 500000)), ((mkRat (25951) 250000), (mkRat (401303) 1000000)), ((mkRat (18939) 200000), (mkRat (65589) 250000)), ((mkRat (64301) 500000), (mkRat (303069) 1000000)), ((mkRat (1177) 3125), (mkRat (308029) 500000)), ((mkRat (2489) 8000), (mkRat (594793) 1000000)), ((mkRat (244713) 1000000), (mkRat (484443) 1000000)), ((mkRat (894369) 1000000), 1), ((mkRat (244203) 500000), (mkRat (21411) 25000)), ((mkRat (759539) 1000000), (mkRat (878833) 1000000)), ((mkRat (45029) 62500), 1), ((mkRat (7631) 20000), (mkRat (771163) 1000000)), ((mkRat (16119) 31250), (mkRat (856011) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1CutData1 = some bittt_node_rmpppmmmmmpppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1CutData2 : List Cut := (bittt_node_rmpppmmmmmpppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmmpppStage1CutBox2 : Box := [((mkRat (79969) 100000), (mkRat (487401) 500000)), ((mkRat (531) 1250), (mkRat (891003) 1000000)), ((mkRat (25951) 250000), (mkRat (401303) 1000000)), ((mkRat (95403) 1000000), (mkRat (64137) 250000)), ((mkRat (64301) 500000), (mkRat (303069) 1000000)), ((mkRat (1177) 3125), (mkRat (308029) 500000)), ((mkRat (2489) 8000), (mkRat (594793) 1000000)), ((mkRat (244713) 1000000), (mkRat (484443) 1000000)), ((mkRat (894369) 1000000), 1), ((mkRat (244203) 500000), (mkRat (21411) 25000)), ((mkRat (47639) 62500), (mkRat (878833) 1000000)), ((mkRat (45029) 62500), 1), ((mkRat (7631) 20000), (mkRat (771163) 1000000)), ((mkRat (16119) 31250), (mkRat (856011) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage1CutBox1 bittt_node_rmpppmmmmmpppStage1CutData2 = some bittt_node_rmpppmmmmmpppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1CutData3 : List Cut := (bittt_node_rmpppmmmmmpppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmmpppStage1CutBox3 : Box := [((mkRat (79969) 100000), (mkRat (965663) 1000000)), ((mkRat (531) 1250), (mkRat (435191) 500000)), ((mkRat (25951) 250000), (mkRat (401303) 1000000)), ((mkRat (95403) 1000000), (mkRat (64137) 250000)), ((mkRat (64301) 500000), (mkRat (303069) 1000000)), ((mkRat (1177) 3125), (mkRat (308029) 500000)), ((mkRat (342899) 1000000), (mkRat (594793) 1000000)), ((mkRat (244713) 1000000), (mkRat (484443) 1000000)), ((mkRat (894369) 1000000), 1), ((mkRat (30933) 62500), (mkRat (21411) 25000)), ((mkRat (47639) 62500), (mkRat (175287) 200000)), ((mkRat (45029) 62500), 1), ((mkRat (7631) 20000), (mkRat (771163) 1000000)), ((mkRat (16119) 31250), (mkRat (856011) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage1CutBox2 bittt_node_rmpppmmmmmpppStage1CutData3 = some bittt_node_rmpppmmmmmpppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1CutData4 : List Cut := (bittt_node_rmpppmmmmmpppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmmpppStage1CutBox4 : Box := [((mkRat (79969) 100000), (mkRat (965663) 1000000)), ((mkRat (531) 1250), (mkRat (435191) 500000)), ((mkRat (25951) 250000), (mkRat (401303) 1000000)), ((mkRat (95403) 1000000), (mkRat (64137) 250000)), ((mkRat (131271) 1000000), (mkRat (303069) 1000000)), ((mkRat (422313) 1000000), (mkRat (308029) 500000)), ((mkRat (342899) 1000000), (mkRat (594793) 1000000)), ((mkRat (244713) 1000000), (mkRat (470343) 1000000)), ((mkRat (894369) 1000000), 1), ((mkRat (30933) 62500), (mkRat (21411) 25000)), ((mkRat (47639) 62500), (mkRat (175287) 200000)), ((mkRat (45029) 62500), 1), ((mkRat (7631) 20000), (mkRat (771163) 1000000)), ((mkRat (16119) 31250), (mkRat (851781) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage1Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage1CutBox3 bittt_node_rmpppmmmmmpppStage1CutData4 = some bittt_node_rmpppmmmmmpppStage1CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1CutData5 : List Cut := (bittt_node_rmpppmmmmmpppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmmpppStage1CutBox5 : Box := [((mkRat (79969) 100000), (mkRat (965663) 1000000)), ((mkRat (531) 1250), (mkRat (435191) 500000)), ((mkRat (25951) 250000), (mkRat (401303) 1000000)), ((mkRat (95403) 1000000), (mkRat (64137) 250000)), ((mkRat (131271) 1000000), (mkRat (303069) 1000000)), ((mkRat (422313) 1000000), (mkRat (308029) 500000)), ((mkRat (69851) 200000), (mkRat (563833) 1000000)), ((mkRat (26271) 100000), (mkRat (470343) 1000000)), ((mkRat (894369) 1000000), 1), ((mkRat (30933) 62500), (mkRat (21411) 25000)), ((mkRat (47639) 62500), (mkRat (175287) 200000)), ((mkRat (45029) 62500), 1), ((mkRat (49299) 125000), (mkRat (751151) 1000000)), ((mkRat (16119) 31250), (mkRat (851781) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage1Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage1CutBox4 bittt_node_rmpppmmmmmpppStage1CutData5 = some bittt_node_rmpppmmmmmpppStage1CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1CutData6 : List Cut := (bittt_node_rmpppmmmmmpppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmmpppStage1CutBox6 : Box := [((mkRat (79969) 100000), (mkRat (965663) 1000000)), ((mkRat (531) 1250), (mkRat (435191) 500000)), ((mkRat (25951) 250000), (mkRat (200417) 500000)), ((mkRat (95403) 1000000), (mkRat (64137) 250000)), ((mkRat (131271) 1000000), (mkRat (303069) 1000000)), ((mkRat (422313) 1000000), (mkRat (609973) 1000000)), ((mkRat (69851) 200000), (mkRat (563833) 1000000)), ((mkRat (26271) 100000), (mkRat (470343) 1000000)), ((mkRat (901211) 1000000), 1), ((mkRat (30933) 62500), (mkRat (21411) 25000)), ((mkRat (47639) 62500), (mkRat (175287) 200000)), ((mkRat (45029) 62500), 1), ((mkRat (49299) 125000), (mkRat (751151) 1000000)), ((mkRat (551359) 1000000), (mkRat (851781) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage1Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage1CutBox5 bittt_node_rmpppmmmmmpppStage1CutData6 = some bittt_node_rmpppmmmmmpppStage1CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1CutData7 : List Cut := (bittt_node_rmpppmmmmmpppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmmpppStage1CutBox7 : Box := [((mkRat (79969) 100000), (mkRat (965663) 1000000)), ((mkRat (531) 1250), (mkRat (435191) 500000)), ((mkRat (106849) 1000000), (mkRat (200417) 500000)), ((mkRat (95403) 1000000), (mkRat (25103) 100000)), ((mkRat (131271) 1000000), (mkRat (299093) 1000000)), ((mkRat (422313) 1000000), (mkRat (609973) 1000000)), ((mkRat (69851) 200000), (mkRat (563833) 1000000)), ((mkRat (26271) 100000), (mkRat (470343) 1000000)), ((mkRat (901211) 1000000), 1), ((mkRat (30933) 62500), (mkRat (853423) 1000000)), ((mkRat (47639) 62500), (mkRat (175287) 200000)), ((mkRat (363373) 500000), 1), ((mkRat (49299) 125000), (mkRat (751151) 1000000)), ((mkRat (551359) 1000000), (mkRat (851781) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage1Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage1CutBox6 bittt_node_rmpppmmmmmpppStage1CutData7 = some bittt_node_rmpppmmmmmpppStage1CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1CutData8 : List Cut := (bittt_node_rmpppmmmmmpppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmmpppStage1CutBox8 : Box := [((mkRat (79969) 100000), (mkRat (965663) 1000000)), ((mkRat (531) 1250), (mkRat (433781) 500000)), ((mkRat (106849) 1000000), (mkRat (200417) 500000)), ((mkRat (48153) 500000), (mkRat (25103) 100000)), ((mkRat (131271) 1000000), (mkRat (299093) 1000000)), ((mkRat (422313) 1000000), (mkRat (609973) 1000000)), ((mkRat (69851) 200000), (mkRat (563833) 1000000)), ((mkRat (26271) 100000), (mkRat (470343) 1000000)), ((mkRat (901211) 1000000), 1), ((mkRat (249903) 500000), (mkRat (853423) 1000000)), ((mkRat (763333) 1000000), (mkRat (875431) 1000000)), ((mkRat (363373) 500000), 1), ((mkRat (49299) 125000), (mkRat (751151) 1000000)), ((mkRat (551359) 1000000), (mkRat (851781) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage1Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage1CutBox7 bittt_node_rmpppmmmmmpppStage1CutData8 = some bittt_node_rmpppmmmmmpppStage1CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1CutData9 : List Cut := (bittt_node_rmpppmmmmmpppStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmmpppStage1CutBox9 : Box := [((mkRat (79969) 100000), (mkRat (192183) 200000)), ((mkRat (531) 1250), (mkRat (433781) 500000)), ((mkRat (106849) 1000000), (mkRat (200417) 500000)), ((mkRat (48153) 500000), (mkRat (25103) 100000)), ((mkRat (133671) 1000000), (mkRat (299093) 1000000)), ((mkRat (424153) 1000000), (mkRat (609973) 1000000)), ((mkRat (69851) 200000), (mkRat (563833) 1000000)), ((mkRat (26271) 100000), (mkRat (462321) 1000000)), ((mkRat (901211) 1000000), 1), ((mkRat (249903) 500000), (mkRat (853423) 1000000)), ((mkRat (763333) 1000000), (mkRat (875431) 1000000)), ((mkRat (363373) 500000), 1), ((mkRat (49299) 125000), (mkRat (751151) 1000000)), ((mkRat (551359) 1000000), (mkRat (848741) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage1Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage1CutBox8 bittt_node_rmpppmmmmmpppStage1CutData9 = some bittt_node_rmpppmmmmmpppStage1CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1CutData10 : List Cut := (bittt_node_rmpppmmmmmpppStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmmpppStage1CutBox10 : Box := [((mkRat (79969) 100000), (mkRat (192183) 200000)), ((mkRat (531) 1250), (mkRat (433781) 500000)), ((mkRat (106849) 1000000), (mkRat (200417) 500000)), ((mkRat (48153) 500000), (mkRat (25103) 100000)), ((mkRat (133671) 1000000), (mkRat (299093) 1000000)), ((mkRat (424153) 1000000), (mkRat (609973) 1000000)), ((mkRat (349959) 1000000), (mkRat (69903) 125000)), ((mkRat (267559) 1000000), (mkRat (462321) 1000000)), ((mkRat (901211) 1000000), 1), ((mkRat (249903) 500000), (mkRat (853423) 1000000)), ((mkRat (763333) 1000000), (mkRat (875431) 1000000)), ((mkRat (363373) 500000), 1), ((mkRat (199141) 500000), (mkRat (93211) 125000)), ((mkRat (551359) 1000000), (mkRat (848741) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage1Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage1CutBox9 bittt_node_rmpppmmmmmpppStage1CutData10 = some bittt_node_rmpppmmmmmpppStage1CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1CutData11 : List Cut := (bittt_node_rmpppmmmmmpppStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmmpppStage1CutBox11 : Box := [((mkRat (79969) 100000), (mkRat (192183) 200000)), ((mkRat (531) 1250), (mkRat (433781) 500000)), ((mkRat (106849) 1000000), (mkRat (100059) 250000)), ((mkRat (48153) 500000), (mkRat (25103) 100000)), ((mkRat (133671) 1000000), (mkRat (148007) 500000)), ((mkRat (424153) 1000000), (mkRat (151279) 250000)), ((mkRat (349959) 1000000), (mkRat (69903) 125000)), ((mkRat (267559) 1000000), (mkRat (462321) 1000000)), ((mkRat (36249) 40000), 1), ((mkRat (249903) 500000), (mkRat (853423) 1000000)), ((mkRat (763333) 1000000), (mkRat (875431) 1000000)), ((mkRat (363373) 500000), 1), ((mkRat (199141) 500000), (mkRat (93211) 125000)), ((mkRat (554609) 1000000), (mkRat (848741) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage1Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage1CutBox10 bittt_node_rmpppmmmmmpppStage1CutData11 = some bittt_node_rmpppmmmmmpppStage1CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1CutData12 : List Cut := (bittt_node_rmpppmmmmmpppStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmmpppStage1CutBox12 : Box := [((mkRat (79969) 100000), (mkRat (192183) 200000)), ((mkRat (531) 1250), (mkRat (433781) 500000)), ((mkRat (26799) 250000), (mkRat (100059) 250000)), ((mkRat (48153) 500000), (mkRat (24819) 100000)), ((mkRat (133671) 1000000), (mkRat (148007) 500000)), ((mkRat (424153) 1000000), (mkRat (151279) 250000)), ((mkRat (349959) 1000000), (mkRat (69903) 125000)), ((mkRat (267559) 1000000), (mkRat (462321) 1000000)), ((mkRat (36249) 40000), 1), ((mkRat (249903) 500000), (mkRat (852183) 1000000)), ((mkRat (764401) 1000000), (mkRat (875431) 1000000)), ((mkRat (731019) 1000000), 1), ((mkRat (199141) 500000), (mkRat (93211) 125000)), ((mkRat (554609) 1000000), (mkRat (848741) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage1Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage1CutBox11 bittt_node_rmpppmmmmmpppStage1CutData12 = some bittt_node_rmpppmmmmmpppStage1CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1CutData13 : List Cut := (bittt_node_rmpppmmmmmpppStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmmpppStage1CutBox13 : Box := [((mkRat (79969) 100000), (mkRat (479073) 500000)), ((mkRat (531) 1250), (mkRat (173103) 200000)), ((mkRat (26799) 250000), (mkRat (100059) 250000)), ((mkRat (48391) 500000), (mkRat (24819) 100000)), ((mkRat (133671) 1000000), (mkRat (148007) 500000)), ((mkRat (424153) 1000000), (mkRat (151279) 250000)), ((mkRat (349959) 1000000), (mkRat (69903) 125000)), ((mkRat (267559) 1000000), (mkRat (462321) 1000000)), ((mkRat (36249) 40000), 1), ((mkRat (250967) 500000), (mkRat (852183) 1000000)), ((mkRat (764401) 1000000), (mkRat (437583) 500000)), ((mkRat (731019) 1000000), 1), ((mkRat (199141) 500000), (mkRat (93211) 125000)), ((mkRat (554609) 1000000), (mkRat (848741) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage1Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage1CutBox12 bittt_node_rmpppmmmmmpppStage1CutData13 = some bittt_node_rmpppmmmmmpppStage1CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1CutData14 : List Cut := (bittt_node_rmpppmmmmmpppStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmmmpppStage1CutBox14 : Box := [((mkRat (79969) 100000), (mkRat (479073) 500000)), ((mkRat (531) 1250), (mkRat (173103) 200000)), ((mkRat (26799) 250000), (mkRat (100059) 250000)), ((mkRat (48391) 500000), (mkRat (24819) 100000)), ((mkRat (2681) 20000), (mkRat (148007) 500000)), ((mkRat (106157) 250000), (mkRat (151279) 250000)), ((mkRat (349959) 1000000), (mkRat (69903) 125000)), ((mkRat (16791) 62500), (mkRat (14291) 31250)), ((mkRat (36249) 40000), 1), ((mkRat (250967) 500000), (mkRat (852183) 1000000)), ((mkRat (764401) 1000000), (mkRat (437583) 500000)), ((mkRat (731019) 1000000), 1), ((mkRat (199141) 500000), (mkRat (93211) 125000)), ((mkRat (554609) 1000000), (mkRat (847693) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage1Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage1CutBox13 bittt_node_rmpppmmmmmpppStage1CutData14 = some bittt_node_rmpppmmmmmpppStage1CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1CutData15 : List Cut := (bittt_node_rmpppmmmmmpppStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmpppmmmmmpppStage1CutBox15 : Box := [((mkRat (79969) 100000), (mkRat (479073) 500000)), ((mkRat (531) 1250), (mkRat (173103) 200000)), ((mkRat (26799) 250000), (mkRat (100059) 250000)), ((mkRat (48391) 500000), (mkRat (24819) 100000)), ((mkRat (2681) 20000), (mkRat (148007) 500000)), ((mkRat (106157) 250000), (mkRat (151279) 250000)), ((mkRat (350193) 1000000), (mkRat (139167) 250000)), ((mkRat (16791) 62500), (mkRat (14291) 31250)), ((mkRat (36249) 40000), 1), ((mkRat (250967) 500000), (mkRat (852183) 1000000)), ((mkRat (764401) 1000000), (mkRat (437583) 500000)), ((mkRat (731019) 1000000), 1), ((mkRat (398859) 1000000), (mkRat (743017) 1000000)), ((mkRat (34729) 62500), (mkRat (847693) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage1Cut15_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage1CutBox14 bittt_node_rmpppmmmmmpppStage1CutData15 = some bittt_node_rmpppmmmmmpppStage1CutBox15 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppStage1CutData16 : List Cut := (bittt_node_rmpppmmmmmpppStage1.coordinate.updates.drop 75).take 4
def bittt_node_rmpppmmmmmpppStage1CutBox16 : Box := [((mkRat (79969) 100000), (mkRat (479073) 500000)), ((mkRat (531) 1250), (mkRat (173103) 200000)), ((mkRat (26799) 250000), (mkRat (399919) 1000000)), ((mkRat (48391) 500000), (mkRat (24819) 100000)), ((mkRat (2681) 20000), (mkRat (7367) 25000)), ((mkRat (106157) 250000), (mkRat (603073) 1000000)), ((mkRat (350193) 1000000), (mkRat (139167) 250000)), ((mkRat (16791) 62500), (mkRat (14291) 31250)), ((mkRat (727) 800), 1), ((mkRat (250967) 500000), (mkRat (852183) 1000000)), ((mkRat (764401) 1000000), (mkRat (437583) 500000)), ((mkRat (731019) 1000000), 1), ((mkRat (398859) 1000000), (mkRat (743017) 1000000)), ((mkRat (34729) 62500), (mkRat (847693) 1000000))]
theorem bittt_node_rmpppmmmmmpppStage1Cut16_checked : fastRefineBox (bittt_node_rmpppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage1CutBox15 bittt_node_rmpppmmmmmpppStage1CutData16 = some bittt_node_rmpppmmmmmpppStage1CutBox16 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1.coordinate.updates = some bittt_node_rmpppmmmmmpppStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmmpppStage1CutData1 ++ (bittt_node_rmpppmmmmmpppStage1CutData2 ++ (bittt_node_rmpppmmmmmpppStage1CutData3 ++ (bittt_node_rmpppmmmmmpppStage1CutData4 ++ (bittt_node_rmpppmmmmmpppStage1CutData5 ++ (bittt_node_rmpppmmmmmpppStage1CutData6 ++ (bittt_node_rmpppmmmmmpppStage1CutData7 ++ (bittt_node_rmpppmmmmmpppStage1CutData8 ++ (bittt_node_rmpppmmmmmpppStage1CutData9 ++ (bittt_node_rmpppmmmmmpppStage1CutData10 ++ (bittt_node_rmpppmmmmmpppStage1CutData11 ++ (bittt_node_rmpppmmmmmpppStage1CutData12 ++ (bittt_node_rmpppmmmmmpppStage1CutData13 ++ (bittt_node_rmpppmmmmmpppStage1CutData14 ++ (bittt_node_rmpppmmmmmpppStage1CutData15 ++ (bittt_node_rmpppmmmmmpppStage1CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmmpppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmmpppStage1CutBox16 = bittt_node_rmpppmmmmmpppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage1Input updates = some bittt_node_rmpppmmmmmpppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage1Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage1Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage1Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage1Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage1Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage1Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage1Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage1Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage1Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage1Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage1Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage1Cut14_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpppStage1Cut15_checked (bittt_node_rmpppmmmmmpppStage1Cut16_checked)))))))))))))))))

theorem bittt_node_rmpppmmmmmpppStage1Coordinate_checked :
    bittt_node_rmpppmmmmmpppStage1.coordinate.check .bittt bittt_node_rmpppmmmmmpppStage1Input bittt_node_rmpppmmmmmpppStage1Facts6 bittt_node_rmpppmmmmmpppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmmpppStage1Factors_checked bittt_node_rmpppmmmmmpppStage1Cuts_checked

theorem bittt_node_rmpppmmmmmpppStage1_checked : bittt_node_rmpppmmmmmpppStage1.check .bittt bittt_node_rmpppmmmmmpppStage1Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmmpppStage1Signs_checked bittt_node_rmpppmmmmmpppStage1Area_checked (bittt_node_rmpppmmmmmpppStage1Records_eq ▸ bittt_node_rmpppmmmmmpppStage1Coordinate_checked)

def bittt_node_rmpppmmmmmpppEndInput : Box := [((mkRat (79969) 100000), (mkRat (479073) 500000)), ((mkRat (531) 1250), (mkRat (173103) 200000)), ((mkRat (26799) 250000), (mkRat (399919) 1000000)), ((mkRat (48391) 500000), (mkRat (24819) 100000)), ((mkRat (2681) 20000), (mkRat (7367) 25000)), ((mkRat (106157) 250000), (mkRat (603073) 1000000)), ((mkRat (350193) 1000000), (mkRat (139167) 250000)), ((mkRat (16791) 62500), (mkRat (14291) 31250)), ((mkRat (727) 800), 1), ((mkRat (250967) 500000), (mkRat (852183) 1000000)), ((mkRat (764401) 1000000), (mkRat (437583) 500000)), ((mkRat (731019) 1000000), 1), ((mkRat (398859) 1000000), (mkRat (743017) 1000000)), ((mkRat (34729) 62500), (mkRat (847693) 1000000))]

def bittt_node_rmpppmmmmmpppEndFacts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmpppmmmmmpppEndSignData1 : List SignStep := (bittt_node_rmpppmmmmmpppEnd.signs.drop 0).take 8
def bittt_node_rmpppmmmmmpppEndFacts1 : List SFact := bittt_node_rmpppmmmmmpppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpppEndFacts0
theorem bittt_node_rmpppmmmmmpppEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts0 bittt_node_rmpppmmmmmpppEndSignData1 = some bittt_node_rmpppmmmmmpppEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppEndSignData2 : List SignStep := (bittt_node_rmpppmmmmmpppEnd.signs.drop 8).take 8
def bittt_node_rmpppmmmmmpppEndFacts2 : List SFact := bittt_node_rmpppmmmmmpppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpppEndFacts1
theorem bittt_node_rmpppmmmmmpppEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts1 bittt_node_rmpppmmmmmpppEndSignData2 = some bittt_node_rmpppmmmmmpppEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppEndSignData3 : List SignStep := (bittt_node_rmpppmmmmmpppEnd.signs.drop 16).take 8
def bittt_node_rmpppmmmmmpppEndFacts3 : List SFact := bittt_node_rmpppmmmmmpppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpppEndFacts2
theorem bittt_node_rmpppmmmmmpppEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts2 bittt_node_rmpppmmmmmpppEndSignData3 = some bittt_node_rmpppmmmmmpppEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppEndSignData4 : List SignStep := (bittt_node_rmpppmmmmmpppEnd.signs.drop 24).take 8
def bittt_node_rmpppmmmmmpppEndFacts4 : List SFact := bittt_node_rmpppmmmmmpppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpppEndFacts3
theorem bittt_node_rmpppmmmmmpppEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts3 bittt_node_rmpppmmmmmpppEndSignData4 = some bittt_node_rmpppmmmmmpppEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppEndSignData5 : List SignStep := (bittt_node_rmpppmmmmmpppEnd.signs.drop 32).take 8
def bittt_node_rmpppmmmmmpppEndFacts5 : List SFact := bittt_node_rmpppmmmmmpppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpppEndFacts4
theorem bittt_node_rmpppmmmmmpppEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts4 bittt_node_rmpppmmmmmpppEndSignData5 = some bittt_node_rmpppmmmmmpppEndFacts5 := by
  decide +kernel

def bittt_node_rmpppmmmmmpppEndSignData6 : List SignStep := (bittt_node_rmpppmmmmmpppEnd.signs.drop 40).take 5
def bittt_node_rmpppmmmmmpppEndFacts6 : List SFact := bittt_node_rmpppmmmmmpppEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpppEndFacts5
theorem bittt_node_rmpppmmmmmpppEndSigns6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts5 bittt_node_rmpppmmmmmpppEndSignData6 = some bittt_node_rmpppmmmmmpppEndFacts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts0 bittt_node_rmpppmmmmmpppEnd.signs = some bittt_node_rmpppmmmmmpppEndFacts6 := by
  let chunks := bittt_node_rmpppmmmmmpppEndSignData1 ++ (bittt_node_rmpppmmmmmpppEndSignData2 ++ (bittt_node_rmpppmmmmmpppEndSignData3 ++ (bittt_node_rmpppmmmmmpppEndSignData4 ++ (bittt_node_rmpppmmmmmpppEndSignData5 ++ (bittt_node_rmpppmmmmmpppEndSignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmmpppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts0 steps = some bittt_node_rmpppmmmmmpppEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmmpppEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmmmmpppEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmmmmpppEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmmmmpppEndSigns4_checked (replaySigns_compose bittt_node_rmpppmmmmmpppEndSigns5_checked (bittt_node_rmpppmmmmmpppEndSigns6_checked))))))

theorem bittt_node_rmpppmmmmmpppEndSeeds0_checked :
    (listSlice bittt_node_rmpppmmmmmpppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndSeeds1_checked :
    (listSlice bittt_node_rmpppmmmmmpppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndSeeds2_checked :
    (listSlice bittt_node_rmpppmmmmmpppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndSeeds3_checked :
    (listSlice bittt_node_rmpppmmmmmpppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndSeeds4_checked :
    (listSlice bittt_node_rmpppmmmmmpppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndSeeds5_checked :
    (listSlice bittt_node_rmpppmmmmmpppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndSeeds6_checked :
    (listSlice bittt_node_rmpppmmmmmpppEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndSeeds7_checked :
    (listSlice bittt_node_rmpppmmmmmpppEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndSeeds8_checked :
    (listSlice bittt_node_rmpppmmmmmpppEnd.area.seeds (64,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndSeeds_checked : bittt_node_rmpppmmmmmpppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmpppEndSeeds0_checked, bittt_node_rmpppmmmmmpppEndSeeds1_checked, bittt_node_rmpppmmmmmpppEndSeeds2_checked, bittt_node_rmpppmmmmmpppEndSeeds3_checked, bittt_node_rmpppmmmmmpppEndSeeds4_checked, bittt_node_rmpppmmmmmpppEndSeeds5_checked, bittt_node_rmpppmmmmmpppEndSeeds6_checked, bittt_node_rmpppmmmmmpppEndSeeds7_checked, bittt_node_rmpppmmmmmpppEndSeeds8_checked]

def bittt_node_rmpppmmmmmpppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (79969) 100000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (214396889) 2000000000))⟩,
    ⟨17, true, ((mkRat (823) 1000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (31896355371) 100000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (531) 1250))⟩,
    ⟨25, true, ((mkRat (56369367) 312500000))⟩,
    ⟨27, true, ((mkRat (133263477) 625000000))⟩,
    ⟨34, true, ((mkRat (90074410339) 100000000000))⟩,
    ⟨35, true, ((mkRat (7669496727) 25000000000))⟩,
    ⟨37, true, ((mkRat (20403) 200000))⟩,
    ⟨38, true, ((mkRat (190511744223) 500000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (823) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (479073) 500000))⟩,
    ⟨16, false, ((mkRat (66671152191) 125000000000))⟩,
    ⟨17, false, ((mkRat (479073) 500000))⟩,
    ⟨18, false, ((mkRat (209634200559) 250000000000))⟩,
    ⟨34, false, ((mkRat (123703169591) 125000000000))⟩,
    ⟨35, false, ((mkRat (2943516881) 5000000000))⟩,
    ⟨46, false, ((mkRat (16583341719) 31250000000))⟩,
    ⟨47, false, ((mkRat (237855455903) 250000000000))⟩,
    ⟨48, false, ((mkRat (402208259571) 500000000000))⟩,
    ⟨57, false, ((mkRat (5357887473) 10000000000))⟩,
    ⟨123, false, ((mkRat (901263963) 1250000000))⟩,
    ⟨158, false, ((mkRat (119812587677) 250000000000))⟩,
    ⟨235, false, ((mkRat (9263280777) 20000000000))⟩,
    ⟨247, false, ((mkRat (427365681647) 500000000000))⟩,
    ⟨348, false, ((mkRat (10858505449) 15625000000))⟩,
    ⟨457, false, ((mkRat (25708875157) 50000000000))⟩,
    ⟨12, true, ((mkRat (19029) 50000))⟩,
    ⟨16, true, ((mkRat (146599) 500000))⟩,
    ⟨19, false, ((mkRat (293073) 500000))⟩,
    ⟨49, false, ((mkRat (289711) 500000))⟩,
    ⟨15, true, ((mkRat (53859) 500000))⟩,
    ⟨36, true, ((mkRat (117961) 1000000))⟩,
    ⟨39, true, ((mkRat (147027) 500000))⟩,
    ⟨134, true, ((mkRat (141637) 1000000))⟩,
    ⟨135, true, ((mkRat (79109) 500000))⟩,
    ⟨124, true, ((mkRat (152719) 1000000))⟩,
    ⟨139, true, ((mkRat (29309) 250000))⟩,
    ⟨136, true, ((mkRat (158033) 1000000))⟩,
    ⟨134, true, ((mkRat (319) 2000))⟩,
    ⟨147, true, ((mkRat (1059) 10000))⟩,
    ⟨479, true, ((mkRat (110719) 1000000))⟩,
    ⟨37, true, ((mkRat (79573) 500000))⟩,
    ⟨379, true, ((mkRat (51229) 500000))⟩,
    ⟨347, true, ((mkRat (74473) 250000))⟩,
    ⟨135, true, ((mkRat (4037) 20000))⟩,
    ⟨345, true, ((mkRat (23527) 100000))⟩,
    ⟨139, true, ((mkRat (5711) 40000))⟩,
    ⟨136, true, ((mkRat (205513) 1000000))⟩,
    ⟨236, true, ((mkRat (113061) 1000000))⟩,
    ⟨346, true, ((mkRat (105657) 500000))⟩,
    ⟨479, true, ((mkRat (59829) 500000))⟩,
    ⟨379, true, ((mkRat (123373) 1000000))⟩,
    ⟨56, true, ((mkRat (51937) 500000))⟩,
    ⟨159, true, ((mkRat (94663) 1000000))⟩,
    ⟨158, true, ((mkRat (241313) 1000000))⟩,
    ⟨169, true, ((mkRat (56563) 500000))⟩,
    ⟨137, true, ((mkRat (82603) 250000))⟩,
    ⟨189, true, ((mkRat (126287) 1000000))⟩,
    ⟨347, true, ((mkRat (69883) 200000))⟩,
    ⟨348, true, ((mkRat (329487) 1000000))⟩,
    ⟨678, true, ((mkRat (61687) 500000))⟩,
    ⟨679, true, ((mkRat (2023) 20000))⟩,
    ⟨489, true, ((mkRat (125401) 1000000))⟩,
    ⟨459, true, ((mkRat (1547) 15625))⟩,
    ⟨456, true, ((mkRat (56873) 500000))⟩,
    ⟨567, true, ((mkRat (144129) 1000000))⟩,
    ⟨389, true, ((mkRat (143177) 1000000))⟩,
    ⟨16, true, ((mkRat (19037) 62500))⟩,
    ⟨37, true, ((mkRat (298737) 1000000))⟩,
    ⟨46, true, ((mkRat (15531) 50000))⟩,
    ⟨49, true, ((mkRat (17813) 62500))⟩,
    ⟨467, false, ((mkRat (273901) 500000))⟩,
    ⟨57, true, ((mkRat (341003) 1000000))⟩,
    ⟨78, true, ((mkRat (154687) 500000))⟩,
    ⟨79, true, ((mkRat (5743) 20000))⟩,
    ⟨137, true, ((mkRat (89787) 250000))⟩,
    ⟨138, true, ((mkRat (412239) 1000000))⟩,
    ⟨157, true, ((mkRat (280663) 1000000))⟩,
    ⟨167, true, ((mkRat (76819) 250000))⟩,
    ⟨235, true, ((mkRat (299061) 1000000))⟩,
    ⟨457, true, ((mkRat (155833) 500000))⟩,
    ⟨346, true, ((mkRat (212837) 1000000))⟩,
    ⟨469, true, ((mkRat (134183) 1000000))⟩,
    ⟨345, true, ((mkRat (299517) 1000000))⟩,
    ⟨459, true, ((mkRat (33699) 250000))⟩,
    ⟨35, true, ((mkRat (318193) 1000000))⟩,
    ⟨36, true, ((mkRat (172587) 1000000))⟩,
    ⟨19, false, ((mkRat (144499) 250000))⟩,
    ⟨489, true, ((mkRat (75667) 500000))⟩,
    ⟨379, true, ((mkRat (76751) 500000))⟩,
    ⟨578, true, ((mkRat (158487) 1000000))⟩,
    ⟨467, true, ((mkRat (6236) 15625))⟩,
    ⟨469, true, ((mkRat (27117) 200000))⟩,
    ⟨678, true, ((mkRat (7319) 50000))⟩,
    ⟨679, true, ((mkRat (67173) 500000))⟩,
    ⟨15, true, ((mkRat (113779) 1000000))⟩,
    ⟨35, true, ((mkRat (8801) 25000))⟩,
    ⟨36, true, ((mkRat (185577) 1000000))⟩,
    ⟨46, false, ((mkRat (229659) 500000))⟩,
    ⟨49, false, ((mkRat (272307) 500000))⟩,
    ⟨379, true, ((mkRat (161349) 1000000))⟩,
    ⟨236, true, ((mkRat (128767) 1000000))⟩,
    ⟨46, true, ((mkRat (80453) 250000))⟩,
    ⟨56, true, ((mkRat (53453) 500000))⟩,
    ⟨146, true, ((mkRat (118343) 1000000))⟩,
    ⟨168, true, ((mkRat (366529) 1000000))⟩,
    ⟨169, true, ((mkRat (85269) 500000))⟩,
    ⟨159, true, ((mkRat (139447) 1000000))⟩,
    ⟨47, true, ((mkRat (5313) 6250))⟩,
    ⟨17, true, ((mkRat (844201) 1000000))⟩,
    ⟨12, true, ((mkRat (9679) 25000))⟩,
    ⟨35, true, ((mkRat (385483) 1000000))⟩,
    ⟨49, true, ((mkRat (80199) 250000))⟩,
    ⟨57, true, ((mkRat (68807) 200000))⟩,
    ⟨78, true, ((mkRat (16619) 50000))⟩,
    ⟨79, true, ((mkRat (160173) 500000))⟩,
    ⟨137, true, ((mkRat (99281) 250000))⟩,
    ⟨157, true, ((mkRat (325447) 1000000))⟩,
    ⟨167, true, ((mkRat (99471) 250000))⟩,
    ⟨348, true, ((mkRat (387511) 1000000))⟩,
    ⟨36, true, ((mkRat (47273) 250000))⟩,
    ⟨38, true, ((mkRat (66573) 125000))⟩,
    ⟨134, true, ((mkRat (84847) 500000))⟩,
    ⟨147, true, ((mkRat (109031) 1000000))⟩,
    ⟨15, true, ((mkRat (12109) 100000))⟩,
    ⟨135, true, ((mkRat (121409) 500000))⟩,
    ⟨345, true, ((mkRat (152679) 500000))⟩,
    ⟨138, true, ((mkRat (108081) 250000))⟩,
    ⟨139, true, ((mkRat (21107) 125000))⟩,
    ⟨136, true, ((mkRat (240533) 1000000))⟩,
    ⟨346, true, ((mkRat (32997) 125000))⟩,
    ⟨379, true, ((mkRat (85021) 500000))⟩,
    ⟨479, true, ((mkRat (5037) 40000))⟩,
    ⟨56, true, ((mkRat (124049) 1000000))⟩,
    ⟨678, true, ((mkRat (40987) 250000))⟩,
    ⟨679, true, ((mkRat (27071) 200000))⟩,
    ⟨347, true, ((mkRat (374813) 1000000))⟩,
    ⟨456, true, ((mkRat (4737) 40000))⟩,
    ⟨567, true, ((mkRat (162617) 1000000))⟩,
    ⟨16, true, ((mkRat (338139) 1000000))⟩,
    ⟨19, true, ((mkRat (353537) 1000000))⟩,
    ⟨16, false, ((mkRat (233631) 500000))⟩,
    ⟨37, true, ((mkRat (64827) 200000))⟩,
    ⟨35, true, ((mkRat (406141) 1000000))⟩,
    ⟨46, true, ((mkRat (167737) 500000))⟩,
    ⟨467, false, ((mkRat (130737) 250000))⟩,
    ⟨57, true, ((mkRat (189833) 500000))⟩,
    ⟨78, true, ((mkRat (87487) 250000))⟩,
    ⟨79, true, ((mkRat (64271) 200000))⟩,
    ⟨137, true, ((mkRat (215949) 500000))⟩,
    ⟨167, true, ((mkRat (398893) 1000000))⟩,
    ⟨347, true, ((mkRat (388967) 1000000))⟩,
    ⟨457, true, ((mkRat (353721) 1000000))⟩,
    ⟨469, true, ((mkRat (30037) 200000))⟩,
    ⟨345, true, ((mkRat (339629) 1000000))⟩,
    ⟨459, true, ((mkRat (76579) 500000))⟩,
    ⟨36, true, ((mkRat (19201) 100000))⟩,
    ⟨19, false, ((mkRat (543791) 1000000))⟩,
    ⟨379, true, ((mkRat (44079) 250000))⟩,
    ⟨35, false, ((mkRat (556997) 1000000))⟩,
    ⟨167, true, ((mkRat (435769) 1000000))⟩,
    ⟨467, true, ((mkRat (222223) 500000))⟩,
    ⟨469, true, ((mkRat (37943) 250000))⟩,
    ⟨679, true, ((mkRat (149683) 1000000))⟩,
    ⟨57, false, ((mkRat (504701) 1000000))⟩,
    ⟨457, false, ((mkRat (119689) 250000))⟩,
    ⟨36, true, ((mkRat (202337) 1000000))⟩,
    ⟨46, false, ((mkRat (51747) 125000))⟩,
    ⟨136, false, ((mkRat (44721) 125000))⟩,
    ⟨678, true, ((mkRat (43141) 250000))⟩,
    ⟨49, false, ((mkRat (252071) 500000))⟩,
    ⟨159, true, ((mkRat (160461) 1000000))⟩,
    ⟨17, true, ((mkRat (216727) 250000))⟩,
    ⟨16, false, ((mkRat (429377) 1000000))⟩,
    ⟨35, true, ((mkRat (209693) 500000))⟩,
    ⟨56, false, ((mkRat (202551) 1000000))⟩,
    ⟨47, true, ((mkRat (21823) 25000))⟩,
    ⟨78, true, ((mkRat (89641) 250000))⟩,
    ⟨79, true, ((mkRat (335683) 1000000))⟩,
    ⟨137, true, ((mkRat (109543) 250000))⟩,
    ⟨157, true, ((mkRat (346461) 1000000))⟩,
    ⟨38, true, ((mkRat (5759) 10000))⟩,
    ⟨134, true, ((mkRat (183317) 1000000))⟩,
    ⟨147, true, ((mkRat (111671) 1000000))⟩,
    ⟨15, true, ((mkRat (35263) 250000))⟩,
    ⟨136, true, ((mkRat (62039) 250000))⟩,
    ⟨56, true, ((mkRat (70247) 500000))⟩,
    ⟨135, true, ((mkRat (278993) 1000000))⟩,
    ⟨345, true, ((mkRat (358277) 1000000))⟩,
    ⟨139, true, ((mkRat (1811) 10000))⟩,
    ⟨136, true, ((mkRat (270879) 1000000))⟩,
    ⟨346, true, ((mkRat (12117) 40000))⟩,
    ⟨379, true, ((mkRat (189907) 1000000))⟩,
    ⟨347, true, ((mkRat (103867) 250000))⟩,
    ⟨456, true, ((mkRat (24667) 200000))⟩,
    ⟨567, true, ((mkRat (181411) 1000000))⟩,
    ⟨13, true, ((mkRat (839431) 1000000))⟩,
    ⟨16, true, ((mkRat (187273) 500000))⟩,
    ⟨17, true, ((mkRat (180663) 200000))⟩,
    ⟨37, true, ((mkRat (36479) 100000))⟩,
    ⟨35, true, ((mkRat (435831) 1000000))⟩,
    ⟨46, true, ((mkRat (356829) 1000000))⟩,
    ⟨47, true, ((mkRat (35771) 40000))⟩,
    ⟨57, true, ((mkRat (82981) 200000))⟩,
    ⟨137, true, ((mkRat (464007) 1000000))⟩,
    ⟨167, true, ((mkRat (436761) 1000000))⟩,
    ⟨467, true, ((mkRat (225839) 500000))⟩,
    ⟨345, true, ((mkRat (188999) 500000))⟩,
    ⟨457, true, ((mkRat (392871) 1000000))⟩,
    ⟨36, true, ((mkRat (56019) 250000))⟩,
    ⟨35, false, ((mkRat (129657) 250000))⟩,
    ⟨167, true, ((mkRat (239079) 500000))⟩,
    ⟨157, false, ((mkRat (397953) 1000000))⟩,
    ⟨17, true, ((mkRat (118213) 125000))⟩,
    ⟨16, false, ((mkRat (96747) 250000))⟩,
    ⟨157, true, ((mkRat (401551) 1000000))⟩]
theorem bittt_node_rmpppmmmmmpppEndRecords_eq : bittt_node_rmpppmmmmmpppEndRecords = bittt_node_rmpppmmmmmpppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmmpppEndArea0_checked :
    bittt_node_rmpppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 bittt_node_rmpppmmmmmpppEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndArea1_checked :
    bittt_node_rmpppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 bittt_node_rmpppmmmmmpppEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndArea2_checked :
    bittt_node_rmpppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 bittt_node_rmpppmmmmmpppEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndArea3_checked :
    bittt_node_rmpppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 bittt_node_rmpppmmmmmpppEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndArea4_checked :
    bittt_node_rmpppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 bittt_node_rmpppmmmmmpppEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndArea5_checked :
    bittt_node_rmpppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 bittt_node_rmpppmmmmmpppEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndArea6_checked :
    bittt_node_rmpppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 bittt_node_rmpppmmmmmpppEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndArea7_checked :
    bittt_node_rmpppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 bittt_node_rmpppmmmmmpppEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndArea8_checked :
    bittt_node_rmpppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 bittt_node_rmpppmmmmmpppEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndArea9_checked :
    bittt_node_rmpppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 bittt_node_rmpppmmmmmpppEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndArea10_checked :
    bittt_node_rmpppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 bittt_node_rmpppmmmmmpppEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndArea11_checked :
    bittt_node_rmpppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 bittt_node_rmpppmmmmmpppEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndArea12_checked :
    bittt_node_rmpppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 bittt_node_rmpppmmmmmpppEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndArea13_checked :
    bittt_node_rmpppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 bittt_node_rmpppmmmmmpppEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndArea14_checked :
    bittt_node_rmpppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 bittt_node_rmpppmmmmmpppEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndArea15_checked :
    bittt_node_rmpppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 bittt_node_rmpppmmmmmpppEndRecords (180,10) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpppEndArea_checked :
    bittt_node_rmpppmmmmmpppEnd.area.check .bittt bittt_node_rmpppmmmmmpppEndInput bittt_node_rmpppmmmmmpppEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmmpppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 10)] bittt_node_rmpppmmmmmpppEndRecords_eq (by decide +kernel) bittt_node_rmpppmmmmmpppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmpppEndArea0_checked, bittt_node_rmpppmmmmmpppEndArea1_checked, bittt_node_rmpppmmmmmpppEndArea2_checked, bittt_node_rmpppmmmmmpppEndArea3_checked, bittt_node_rmpppmmmmmpppEndArea4_checked, bittt_node_rmpppmmmmmpppEndArea5_checked, bittt_node_rmpppmmmmmpppEndArea6_checked, bittt_node_rmpppmmmmmpppEndArea7_checked, bittt_node_rmpppmmmmmpppEndArea8_checked, bittt_node_rmpppmmmmmpppEndArea9_checked, bittt_node_rmpppmmmmmpppEndArea10_checked, bittt_node_rmpppmmmmmpppEndArea11_checked, bittt_node_rmpppmmmmmpppEndArea12_checked, bittt_node_rmpppmmmmmpppEndArea13_checked, bittt_node_rmpppmmmmmpppEndArea14_checked, bittt_node_rmpppmmmmmpppEndArea15_checked]

theorem bittt_node_rmpppmmmmmpppEnd_checked : bittt_node_rmpppmmmmmpppEnd.check .bittt bittt_node_rmpppmmmmmpppEndInput (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmpppmmmmmpppEndSigns_checked bittt_node_rmpppmmmmmpppEndArea_checked
  rw [← bittt_node_rmpppmmmmmpppEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmmmmmppp : Branch :=
  .refine bittt_node_rmpppmmmmmpppStage0 (.refine bittt_node_rmpppmmmmmpppStage1 (.area bittt_node_rmpppmmmmmpppEnd))

theorem bittt_node_rmpppmmmmmppp_checked : bittt_node_rmpppmmmmmppp.check .bittt [((mkRat (694899) 1000000), 1), ((mkRat (175943) 500000), (mkRat (917939) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198447) 500000)), ((mkRat (63537) 500000), (mkRat (374921) 1000000)), ((mkRat (91611) 250000), (mkRat (702629) 1000000)), ((mkRat (154341) 500000), (mkRat (690509) 1000000)), ((mkRat (227959) 1000000), (mkRat (269477) 500000)), ((mkRat (10801) 12500), 1), ((mkRat (109303) 250000), (mkRat (869181) 1000000)), ((mkRat (205743) 500000), (mkRat (87889) 100000)), ((mkRat (613819) 1000000), 1), ((mkRat (377067) 1000000), (mkRat (210927) 250000)), ((mkRat (246621) 500000), (mkRat (108039) 125000))] (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  change bittt_node_rmpppmmmmmpppStage0.check .bittt bittt_node_rmpppmmmmmpppStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) && (bittt_node_rmpppmmmmmpppStage1.check .bittt bittt_node_rmpppmmmmmpppStage1Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) && (bittt_node_rmpppmmmmmpppEnd.check .bittt bittt_node_rmpppmmmmmpppEndInput (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true
  rw [bittt_node_rmpppmmmmmpppStage0_checked, bittt_node_rmpppmmmmmpppStage1_checked, bittt_node_rmpppmmmmmpppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
