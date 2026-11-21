module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmmmppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmmppmStage0 : Stage :=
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
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 8, ((5, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 1, 6), [5], 9, ((1, 6, 9), true)⟩ false ((mkRat (690509) 1000000)),
    .capacity ⟨(1, 4, 5), [], 6, ((4, 5, 6), true)⟩ false ((mkRat (31431821883) 125000000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .capacity ⟨(0, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (80883840289) 125000000000)),
    .mesh (0, 4, 7, 9, 5, 6) true],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (694899) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (16118314173) 125000000000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 7) true, ((mkRat (19231097729) 125000000000))),
    (.floor (0, 3, 4) true, ((mkRat (95266909697) 113375000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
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
    (.cost (2, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (917939) 1000000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (198447) 500000))),
    (.cap (0, 1, 6) false .box, ((mkRat (690509) 1000000))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (83761015811) 226750000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (917939) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (797855137959) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (990577891) 1000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (344877375919) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (239834821) 250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (191967) 250000))),
    (.cap (2, 3, 4) true .box, ((mkRat (85291469057) 113375000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (247544244564671) 453500000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (47023577047) 62500000000)))], #[⟨.relation (.fan (0, 4, 7) 5), [61, 45, 12], ⟨areaIndex (0, 5, 7), false, ((mkRat (29367) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [61, 13, 21], ⟨areaIndex (4, 6, 7), false, ((mkRat (29367) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [61, 46, 21], ⟨areaIndex (0, 4, 6), false, ((mkRat (29367) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [61, 47, 24], ⟨areaIndex (0, 4, 9), false, ((mkRat (29367) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [12, 3, 1, 18, 61], ⟨areaIndex (0, 1, 5), true, ((mkRat (23581) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [8, 21, 10, 13, 61], ⟨areaIndex (0, 3, 6), true, ((mkRat (21701) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [27, 70, 32, 0, 54], ⟨areaIndex (1, 3, 5), true, ((mkRat (21259) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [41, 0, 72, 71, 60], ⟨areaIndex (1, 3, 6), true, ((mkRat (55207) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [34, 8, 38, 4, 63], ⟨areaIndex (0, 3, 7), true, ((mkRat (138367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [40, 1, 31, 8, 69], ⟨areaIndex (1, 3, 4), true, ((mkRat (2309) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [38, 24, 47, 74, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (94553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 6⟩), [67, 66, 45, 21, 14], ⟨areaIndex (5, 6, 7), false, ((mkRat (387633) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [41, 1, 32, 8, 73, 12, 68], ⟨areaIndex (1, 3, 5), true, ((mkRat (165259) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 5), [75, 18, 28, 74, 78, 14, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (38021) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [78, 21, 41, 3, 32, 74, 66], ⟨areaIndex (1, 3, 6), true, ((mkRat (31593) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [79, 21, 44, 74, 41, 14, 66], ⟨areaIndex (3, 4, 6), true, ((mkRat (7293) 40000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [38, 70, 14, 78, 74, 28, 59], ⟨areaIndex (1, 5, 7), true, ((mkRat (176859) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [38, 2, 14, 80, 74, 29, 59], ⟨areaIndex (1, 6, 7), true, ((mkRat (222813) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [78, 15, 9, 30, 70, 39, 52], ⟨areaIndex (4, 5, 8), true, ((mkRat (9837) 100000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 47, 74, 31, 3, 40, 69], ⟨areaIndex (1, 3, 7), true, ((mkRat (60457) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [75, 17, 8, 32, 1, 41, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (50269) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [38, 17, 14, 41, 74, 86, 59], ⟨areaIndex (5, 6, 7), true, ((mkRat (1836) 15625))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [38, 36, 35, 41, 34, 86, 77], ⟨areaIndex (2, 3, 4), true, ((mkRat (78997) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 70, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (70081) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [83, 55, 21], ⟨areaIndex (0, 1, 6), false, ((mkRat (684187) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [38, 8, 61], ⟨areaIndex (0, 3, 7), true, ((mkRat (79971) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [40, 8, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (345941) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [41, 71, 17], ⟨areaIndex (0, 3, 5), true, ((mkRat (58901) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [86, 12, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (143269) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [84, 12, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (28437) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [17, 21, 87], ⟨areaIndex (0, 5, 7), true, ((mkRat (18969) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [40, 76, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (280553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [52, 78, 93, 70, 95, 30, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (142169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [52, 78, 93, 70, 16, 31, 40], ⟨areaIndex (4, 5, 9), true, ((mkRat (61869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [90, 32, 17, 70, 8, 75, 81], ⟨areaIndex (3, 4, 5), true, ((mkRat (246669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [55, 83, 21, 89, 0, 91], ⟨areaIndex (0, 3, 6), true, ((mkRat (109461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [59, 100, 12, 93, 59], ⟨areaIndex (0, 3, 5), false, ((mkRat (650909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [102, 41, 17, 101, 3, 85, 82], ⟨areaIndex (1, 6, 7), true, ((mkRat (260029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [102, 41, 17, 101, 14, 97, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (356947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [102, 41, 17, 101, 24, 76, 49], ⟨areaIndex (6, 7, 9), true, ((mkRat (119797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [68, 86, 17, 12, 92, 40, 42], ⟨areaIndex (3, 5, 9), true, ((mkRat (136297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [61, 45, 96, 12, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (96699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 4, 7, false⟩, [61, 45, 96, 12, 61], ⟨areaIndex (4, 5, 7), false, ((mkRat (140709) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [61, 104, 21, 94, 53, 55], ⟨areaIndex (0, 1, 6), false, ((mkRat (284729) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [61, 104, 21, 94, 8, 91], ⟨areaIndex (0, 3, 6), true, ((mkRat (12923) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [61, 104, 21, 94, 61], ⟨areaIndex (0, 4, 6), false, ((mkRat (509393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [61, 47, 24, 16, 91, 97], ⟨areaIndex (3, 7, 9), true, ((mkRat (12137) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [66, 87, 21, 17, 4, 33, 34], ⟨areaIndex (2, 3, 6), true, ((mkRat (122451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [65, 50, 43, 106, 75, 28, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (9977) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [108, 49, 47, 99, 88, 33, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (16809) 125000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [12], ⟨areaIndex (0, 4, 7), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 3), [], ⟨areaIndex (5, 6, 9), false, ((mkRat (93) 625))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [32, 107, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (282699) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [41, 110, 17], ⟨areaIndex (0, 3, 5), true, ((mkRat (31523) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [98, 12, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (328169) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [99, 12, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (154869) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [21, 22, 105], ⟨areaIndex (0, 7, 9), true, ((mkRat (305797) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [113, 26, 80], ⟨areaIndex (1, 2, 3), true, ((mkRat (46677) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [37, 26, 103], ⟨areaIndex (1, 2, 7), true, ((mkRat (446029) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [113, 36, 41], ⟨areaIndex (2, 3, 5), true, ((mkRat (308451) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [40, 112, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (35387) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [47, 99, 49], ⟨areaIndex (4, 5, 7), true, ((mkRat (154869) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [40, 1, 114, 8, 69], ⟨areaIndex (1, 3, 4), true, ((mkRat (78731) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [126, 122, 47, 91, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (6609) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [41, 1, 32, 8, 80, 12, 111], ⟨areaIndex (1, 3, 5), true, ((mkRat (199229) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [32, 116, 87, 1, 103, 12, 111], ⟨areaIndex (1, 5, 7), true, ((mkRat (109629) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [128, 122, 40, 3, 114, 91, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (134103) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [130, 21, 41, 3, 32, 91, 66], ⟨areaIndex (1, 3, 6), true, ((mkRat (4169) 25000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [100, 21, 86, 91, 41, 116, 66], ⟨areaIndex (3, 4, 6), true, ((mkRat (196817) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 47, 91, 114, 3, 40, 69], ⟨areaIndex (1, 3, 7), true, ((mkRat (15443) 62500))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [123, 47, 34, 114, 124, 40, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (11133) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [128, 17, 8, 32, 1, 41, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (101439) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [126, 17, 116, 41, 91, 137, 59], ⟨areaIndex (5, 6, 7), true, ((mkRat (120263) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 9), [40, 36, 136, 41, 115, 137, 117], ⟨areaIndex (2, 3, 4), true, ((mkRat (219377) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [126, 8, 61], ⟨areaIndex (0, 3, 7), true, ((mkRat (82019) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [137, 12, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (287439) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [127, 61, 12], ⟨areaIndex (0, 5, 7), false, ((mkRat (278301) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [47, 61, 122], ⟨areaIndex (0, 4, 9), false, ((mkRat (560543) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [17, 21, 138], ⟨areaIndex (0, 5, 7), true, ((mkRat (306263) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [40, 129, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (9117) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [51, 25, 5, 107, 92, 132, 115], ⟨areaIndex (3, 5, 9), true, ((mkRat (38901) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [52, 130, 119, 107, 120, 30, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (78919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [52, 133, 110, 118, 121, 114, 40], ⟨areaIndex (4, 6, 9), true, ((mkRat (65009) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [109, 32, 17, 107, 8, 128, 134], ⟨areaIndex (3, 4, 5), true, ((mkRat (137829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [109, 32, 17, 107, 121, 114, 148], ⟨areaIndex (4, 5, 9), true, ((mkRat (34799) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [59, 149, 12, 119, 59], ⟨areaIndex (0, 3, 5), false, ((mkRat (3887) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [151, 41, 17, 110, 3, 135, 131], ⟨areaIndex (1, 6, 7), true, ((mkRat (294411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [151, 41, 17, 110, 116, 145, 127], ⟨areaIndex (4, 6, 7), true, ((mkRat (93747) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [151, 41, 17, 110, 122, 129, 49], ⟨areaIndex (6, 7, 9), true, ((mkRat (63363) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [61, 127, 144, 12, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (96967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 4, 7, false⟩, [61, 127, 144, 12, 61], ⟨areaIndex (4, 5, 7), false, ((mkRat (560077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [61, 153, 21, 141, 53, 55], ⟨areaIndex (0, 1, 6), false, ((mkRat (550653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [61, 153, 21, 141, 8, 140], ⟨areaIndex (0, 3, 6), true, ((mkRat (130607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [61, 153, 21, 141, 61], ⟨areaIndex (0, 4, 6), false, ((mkRat (61419) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [61, 47, 122, 121, 140, 145], ⟨areaIndex (3, 7, 9), true, ((mkRat (108897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [142, 138, 21, 17, 4, 125, 34], ⟨areaIndex (2, 3, 6), true, ((mkRat (64499) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [65, 50, 43, 146, 128, 28, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (12621) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [156, 49, 47, 150, 139, 125, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (468) 3125))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 3, 2, 5, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 5) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 4, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 5, 7) false .box), ((mkRat (83786492721) 125000000000))⟩, ⟨.seed (.cost (4, 5, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 5) true .box), ((mkRat (156146287819) 250000000000))⟩⟩) ⟨areaIndex (3, 4, 7), areaIndex (4, 5, 7), areaIndex (3, 5, 7), (mkRat (20164) 15625)⟩, [145, 156], ⟨areaIndex (3, 5, 7), true, ((mkRat (82563) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [32, 155, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (282967) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [41, 158, 17], ⟨areaIndex (0, 3, 5), true, ((mkRat (316607) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [147, 12, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (171919) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [150, 12, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (81299) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [21, 22, 154], ⟨areaIndex (0, 7, 9), true, ((mkRat (156363) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [161, 26, 133], ⟨areaIndex (1, 2, 3), true, ((mkRat (194379) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [37, 26, 152], ⟨areaIndex (1, 2, 7), true, ((mkRat (480411) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [161, 36, 41], ⟨areaIndex (2, 3, 5), true, ((mkRat (157499) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [40, 160, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (294897) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [47, 150, 49], ⟨areaIndex (4, 5, 7), true, ((mkRat (81299) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [40, 1, 162, 8, 143], ⟨areaIndex (1, 3, 4), true, ((mkRat (33357) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [173, 169, 47, 140, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (3501) 31250))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [41, 1, 32, 8, 133, 12, 159], ⟨areaIndex (1, 3, 5), true, ((mkRat (13013) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [32, 116, 138, 1, 152, 12, 159], ⟨areaIndex (1, 5, 7), true, ((mkRat (117169) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [175, 169, 40, 3, 162, 140, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (13891) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [177, 21, 41, 3, 32, 140, 142], ⟨areaIndex (1, 3, 6), true, ((mkRat (89077) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [149, 21, 137, 140, 41, 116, 142], ⟨areaIndex (3, 4, 6), true, ((mkRat (42707) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [175, 5, 8, 25, 1, 172, 52], ⟨areaIndex (2, 4, 5), true, ((mkRat (128947) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 2 6 7), [6, 164, 21, 172, 7, 41, 151], ⟨areaIndex (2, 6, 7), true, ((mkRat (47401) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 47, 140, 162, 3, 40, 143], ⟨areaIndex (1, 3, 7), true, ((mkRat (12999) 50000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [170, 47, 34, 162, 171, 40, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (117497) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [175, 17, 8, 32, 1, 41, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (51153) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [173, 17, 116, 41, 140, 186, 59], ⟨areaIndex (5, 6, 7), true, ((mkRat (60967) 500000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 9), [40, 36, 185, 41, 163, 186, 117], ⟨areaIndex (2, 3, 4), true, ((mkRat (117263) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [173, 8, 61], ⟨areaIndex (0, 3, 7), true, ((mkRat (175839) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [40, 8, 143], ⟨areaIndex (0, 3, 9), true, ((mkRat (186369) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [186, 12, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (144153) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [174, 61, 12], ⟨areaIndex (0, 5, 7), false, ((mkRat (67643) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [47, 61, 169], ⟨areaIndex (0, 4, 9), false, ((mkRat (276807) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [17, 21, 187], ⟨areaIndex (0, 5, 7), true, ((mkRat (153967) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [40, 176, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (18627) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [51, 25, 5, 155, 190, 179, 163], ⟨areaIndex (3, 5, 9), true, ((mkRat (81873) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [52, 177, 166, 155, 167, 30, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (81631) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [52, 180, 158, 165, 168, 162, 40], ⟨areaIndex (4, 6, 9), true, ((mkRat (135407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [157, 32, 17, 155, 8, 175, 181], ⟨areaIndex (3, 4, 5), true, ((mkRat (72191) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [157, 32, 17, 155, 168, 162, 198], ⟨areaIndex (4, 5, 9), true, ((mkRat (72451) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [59, 199, 12, 166, 59], ⟨areaIndex (0, 3, 5), false, ((mkRat (304407) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [201, 41, 17, 158, 3, 184, 178], ⟨areaIndex (1, 6, 7), true, ((mkRat (308471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [201, 41, 17, 158, 116, 195, 174], ⟨areaIndex (4, 6, 7), true, ((mkRat (76823) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [201, 41, 17, 158, 168, 40, 200], ⟨areaIndex (4, 6, 9), true, ((mkRat (139603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [201, 41, 17, 158, 169, 176, 49], ⟨areaIndex (6, 7, 9), true, ((mkRat (129471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [61, 174, 194, 12, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (97129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, true⟩, [61, 174, 194, 12, 57, 58], ⟨areaIndex (0, 2, 5), false, ((mkRat (9299) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [61, 174, 194, 12, 59, 195], ⟨areaIndex (3, 4, 5), false, ((mkRat (547697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 4, 7, false⟩, [61, 174, 194, 12, 61], ⟨areaIndex (4, 5, 7), false, ((mkRat (279203) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [61, 203, 21, 191, 53, 55], ⟨areaIndex (0, 1, 6), false, ((mkRat (541139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [61, 203, 21, 191, 8, 189], ⟨areaIndex (0, 3, 6), true, ((mkRat (67151) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [61, 203, 21, 191, 61], ⟨areaIndex (0, 4, 6), false, ((mkRat (19289) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [61, 47, 169, 168, 189, 195], ⟨areaIndex (3, 7, 9), true, ((mkRat (57099) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [192, 187, 21, 17, 4, 172, 34], ⟨areaIndex (2, 3, 6), true, ((mkRat (8197) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [64, 41, 36, 214, 56, 207], ⟨areaIndex (0, 2, 6), false, ((mkRat (5691) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [65, 50, 43, 196, 175, 28, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (2553) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [209, 49, 47, 200, 188, 172, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (153543) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [25, 5, 206], ⟨areaIndex (0, 1, 2), true, ((mkRat (12763) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [41, 211, 17], ⟨areaIndex (0, 3, 5), true, ((mkRat (160151) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [197, 12, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (174631) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [200, 12, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (165451) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [21, 22, 205], ⟨areaIndex (0, 7, 9), true, ((mkRat (315471) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [214, 26, 180], ⟨areaIndex (1, 2, 3), true, ((mkRat (201153) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [183, 26, 202], ⟨areaIndex (1, 2, 7), true, ((mkRat (496273) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [214, 36, 41], ⟨areaIndex (2, 3, 5), true, ((mkRat (9911) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [40, 213, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (150099) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [47, 200, 49], ⟨areaIndex (4, 5, 7), true, ((mkRat (165451) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [40, 1, 216, 8, 193], ⟨areaIndex (1, 3, 4), true, ((mkRat (170621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [225, 12, 182, 219, 208], ⟨areaIndex (0, 2, 5), true, ((mkRat (129263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [226, 21, 203, 189, 61], ⟨areaIndex (3, 6, 7), true, ((mkRat (49753) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [226, 222, 47, 189, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (115763) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [41, 1, 32, 8, 180, 12, 212], ⟨areaIndex (1, 3, 5), true, ((mkRat (214347) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [32, 116, 187, 1, 202, 12, 212], ⟨areaIndex (1, 5, 7), true, ((mkRat (15113) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [228, 222, 40, 3, 216, 189, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (71051) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [232, 21, 41, 3, 32, 189, 192], ⟨areaIndex (1, 3, 6), true, ((mkRat (93163) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [199, 21, 186, 189, 41, 116, 192], ⟨areaIndex (3, 4, 6), true, ((mkRat (224381) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [228, 229, 8, 25, 1, 225, 52], ⟨areaIndex (2, 4, 5), true, ((mkRat (4053) 31250))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 47, 189, 216, 3, 40, 193], ⟨areaIndex (1, 3, 7), true, ((mkRat (33219) 125000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [223, 47, 34, 216, 224, 40, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (121199) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [228, 17, 8, 32, 1, 41, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (51331) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [226, 17, 116, 41, 189, 240, 59], ⟨areaIndex (5, 6, 7), true, ((mkRat (61857) 500000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 9), [40, 36, 239, 41, 217, 240, 117], ⟨areaIndex (2, 3, 4), true, ((mkRat (3747) 15625))⟩⟩,
    ⟨.relation (.six 6 7 0 1 2 3), [218, 230, 223, 21, 4, 202, 52], ⟨areaIndex (2, 6, 7), true, ((mkRat (24463) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [26, 215, 210], ⟨areaIndex (0, 1, 2), false, ((mkRat (903419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [237, 229, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (351959) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [226, 8, 61], ⟨areaIndex (0, 3, 7), true, ((mkRat (9057) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [40, 8, 193], ⟨areaIndex (0, 3, 9), true, ((mkRat (379667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [240, 12, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (144331) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [227, 61, 12], ⟨areaIndex (0, 5, 7), false, ((mkRat (267719) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [47, 61, 222], ⟨areaIndex (0, 4, 9), false, ((mkRat (550869) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [17, 21, 241], ⟨areaIndex (0, 5, 7), true, ((mkRat (154857) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [40, 231, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (301763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [244, 25, 229, 206, 247, 234, 217], ⟨areaIndex (3, 5, 9), true, ((mkRat (167787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [52, 232, 219, 206, 220, 30, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (82997) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [210, 32, 17, 206, 8, 228, 236], ⟨areaIndex (3, 4, 5), true, ((mkRat (147679) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [210, 32, 17, 206, 221, 216, 204], ⟨areaIndex (4, 5, 9), true, ((mkRat (74083) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [59, 255, 12, 219, 59], ⟨areaIndex (0, 3, 5), false, ((mkRat (30111) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [257, 41, 17, 211, 3, 238, 233], ⟨areaIndex (1, 6, 7), true, ((mkRat (315337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [257, 41, 17, 211, 116, 252, 227], ⟨areaIndex (4, 6, 7), true, ((mkRat (19441) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [257, 41, 17, 211, 221, 40, 256], ⟨areaIndex (4, 6, 9), true, ((mkRat (142041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [257, 41, 17, 211, 222, 231, 49], ⟨areaIndex (6, 7, 9), true, ((mkRat (130871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [61, 227, 251, 12, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (97301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, true⟩, [61, 227, 251, 12, 57, 58], ⟨areaIndex (0, 2, 5), false, ((mkRat (147419) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [61, 227, 251, 12, 59, 252], ⟨areaIndex (3, 4, 5), false, ((mkRat (272749) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 4, 7, false⟩, [61, 227, 251, 12, 61], ⟨areaIndex (4, 5, 7), false, ((mkRat (278313) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [61, 259, 21, 248, 53, 55], ⟨areaIndex (0, 1, 6), false, ((mkRat (107247) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [61, 259, 21, 248, 8, 246], ⟨areaIndex (0, 3, 6), true, ((mkRat (67981) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [61, 259, 21, 248, 61], ⟨areaIndex (0, 4, 6), false, ((mkRat (5969) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [61, 47, 222, 221, 246, 252], ⟨areaIndex (3, 7, 9), true, ((mkRat (14599) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [249, 241, 21, 17, 4, 225, 34], ⟨areaIndex (2, 3, 6), true, ((mkRat (32983) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [64, 41, 36, 270, 56, 263], ⟨areaIndex (0, 2, 6), false, ((mkRat (2823) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [65, 50, 43, 253, 228, 28, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (51297) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [265, 49, 47, 256, 242, 225, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (154979) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [25, 229, 262], ⟨areaIndex (0, 1, 2), true, ((mkRat (79891) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [41, 267, 17], ⟨areaIndex (0, 3, 5), true, ((mkRat (160981) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [254, 12, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (175997) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [256, 12, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (167083) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [21, 22, 261], ⟨areaIndex (0, 7, 9), true, ((mkRat (316871) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [270, 26, 235], ⟨areaIndex (1, 2, 3), true, ((mkRat (205629) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [243, 26, 258], ⟨areaIndex (1, 2, 7), true, ((mkRat (506189) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [270, 36, 41], ⟨areaIndex (2, 3, 5), true, ((mkRat (79483) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [40, 269, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (37849) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [47, 256, 49], ⟨areaIndex (4, 5, 7), true, ((mkRat (167083) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [40, 1, 272, 8, 250], ⟨areaIndex (1, 3, 4), true, ((mkRat (86097) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [281, 12, 237, 275, 264], ⟨areaIndex (0, 2, 5), true, ((mkRat (130751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [282, 21, 259, 246, 61], ⟨areaIndex (3, 6, 7), true, ((mkRat (102769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [40, 278, 47, 247, 250], ⟨areaIndex (3, 7, 9), true, ((mkRat (14699) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [41, 1, 32, 8, 235, 12, 268], ⟨areaIndex (1, 3, 5), true, ((mkRat (4361) 20000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [32, 116, 241, 1, 258, 12, 268], ⟨areaIndex (1, 5, 7), true, ((mkRat (122937) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [284, 278, 40, 3, 272, 246, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (35881) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [288, 21, 41, 3, 32, 246, 249], ⟨areaIndex (1, 3, 6), true, ((mkRat (1519) 8000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [255, 21, 240, 246, 41, 116, 249], ⟨areaIndex (3, 4, 6), true, ((mkRat (229051) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [284, 285, 8, 25, 1, 281, 52], ⟨areaIndex (2, 4, 5), true, ((mkRat (32557) 250000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 47, 246, 272, 3, 40, 250], ⟨areaIndex (1, 3, 7), true, ((mkRat (53643) 200000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [279, 47, 34, 272, 280, 40, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (123541) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [284, 17, 8, 32, 1, 41, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (102809) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [282, 17, 116, 41, 246, 296, 59], ⟨areaIndex (5, 6, 7), true, ((mkRat (62267) 500000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 9), [40, 36, 295, 41, 273, 296, 117], ⟨areaIndex (2, 3, 4), true, ((mkRat (15151) 62500))⟩⟩,
    ⟨.relation (.six 6 7 0 1 2 3), [274, 286, 279, 21, 4, 258, 52], ⟨areaIndex (2, 6, 7), true, ((mkRat (50207) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 47, 298, 278, 245, 287, 59], ⟨areaIndex (2, 7, 9), true, ((mkRat (128057) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [26, 271, 266], ⟨areaIndex (0, 1, 2), false, ((mkRat (178983) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [282, 8, 61], ⟨areaIndex (0, 3, 7), true, ((mkRat (91867) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [40, 8, 250], ⟨areaIndex (0, 3, 9), true, ((mkRat (95603) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [296, 12, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (288809) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [283, 61, 12], ⟨areaIndex (0, 5, 7), false, ((mkRat (266087) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [47, 61, 278], ⟨areaIndex (0, 4, 9), false, ((mkRat (549469) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [17, 21, 297], ⟨areaIndex (0, 5, 7), true, ((mkRat (155267) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [295, 300, 47], ⟨areaIndex (2, 4, 7), true, ((mkRat (172299) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [40, 287, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (37949) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [301, 25, 285, 262, 303, 290, 273], ⟨areaIndex (3, 5, 9), true, ((mkRat (84797) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [52, 288, 275, 262, 276, 30, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (167571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [266, 32, 17, 262, 8, 284, 292], ⟨areaIndex (3, 4, 5), true, ((mkRat (149189) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [266, 32, 17, 262, 277, 272, 260], ⟨areaIndex (4, 5, 9), true, ((mkRat (149913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [59, 312, 12, 275, 59], ⟨areaIndex (0, 3, 5), false, ((mkRat (749) 1250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [314, 41, 17, 267, 3, 294, 289], ⟨areaIndex (1, 6, 7), true, ((mkRat (318893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [314, 41, 17, 267, 116, 309, 283], ⟨areaIndex (4, 6, 7), true, ((mkRat (39121) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [314, 41, 17, 267, 277, 40, 313], ⟨areaIndex (4, 6, 9), true, ((mkRat (8959) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [314, 41, 17, 267, 278, 287, 49], ⟨areaIndex (6, 7, 9), true, ((mkRat (131563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [61, 283, 307, 12, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (97381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, true⟩, [61, 283, 307, 12, 57, 58], ⟨areaIndex (0, 2, 5), false, ((mkRat (586553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [61, 283, 307, 12, 59, 309], ⟨areaIndex (3, 4, 5), false, ((mkRat (272237) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 4, 7, false⟩, [61, 283, 307, 12, 61], ⟨areaIndex (4, 5, 7), false, ((mkRat (277903) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [61, 316, 21, 304, 53, 55], ⟨areaIndex (0, 1, 6), false, ((mkRat (533743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [61, 316, 21, 304, 8, 302], ⟨areaIndex (0, 3, 6), true, ((mkRat (136771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [61, 316, 21, 304, 61], ⟨areaIndex (0, 4, 6), false, ((mkRat (47513) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [61, 47, 278, 277, 7, 308], ⟨areaIndex (2, 7, 9), true, ((mkRat (25747) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [61, 47, 278, 277, 302, 309], ⟨areaIndex (3, 7, 9), true, ((mkRat (14761) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [305, 297, 21, 17, 4, 281, 34], ⟨areaIndex (2, 3, 6), true, ((mkRat (132307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [64, 41, 36, 328, 56, 320], ⟨areaIndex (0, 2, 6), false, ((mkRat (449621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [65, 50, 43, 310, 284, 28, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (102789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [322, 49, 47, 313, 298, 281, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (155637) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [25, 285, 319], ⟨areaIndex (0, 1, 2), true, ((mkRat (80283) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [32, 319, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (283381) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [315, 333, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (347637) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [41, 324, 17], ⟨areaIndex (0, 3, 5), true, ((mkRat (322771) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [311, 12, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (353571) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [313, 12, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (335913) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [21, 22, 318], ⟨areaIndex (0, 7, 9), true, ((mkRat (317563) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [328, 26, 291], ⟨areaIndex (1, 2, 3), true, ((mkRat (207591) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [299, 26, 315], ⟨areaIndex (1, 2, 7), true, ((mkRat (512307) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [328, 36, 41], ⟨areaIndex (2, 3, 5), true, ((mkRat (318307) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [295, 326, 47], ⟨areaIndex (2, 4, 7), true, ((mkRat (86319) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [40, 327, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (38011) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [47, 313, 49], ⟨areaIndex (4, 5, 7), true, ((mkRat (335913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [12, 334, 1, 307, 61], ⟨areaIndex (0, 1, 5), true, ((mkRat (3047) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [40, 1, 330, 8, 306], ⟨areaIndex (1, 3, 4), true, ((mkRat (172931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [341, 12, 293, 335, 321], ⟨areaIndex (0, 2, 5), true, ((mkRat (131569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [342, 338, 47, 7, 61], ⟨areaIndex (2, 7, 9), true, ((mkRat (16151) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [343, 21, 316, 302, 61], ⟨areaIndex (3, 6, 7), true, ((mkRat (104403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [40, 338, 47, 303, 306], ⟨areaIndex (3, 7, 9), true, ((mkRat (118473) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [41, 1, 32, 8, 291, 12, 325], ⟨areaIndex (1, 3, 5), true, ((mkRat (109921) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [32, 116, 297, 1, 315, 12, 325], ⟨areaIndex (1, 5, 7), true, ((mkRat (247967) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [346, 338, 40, 334, 330, 302, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (144331) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [351, 21, 41, 334, 32, 302, 305], ⟨areaIndex (1, 3, 6), true, ((mkRat (192029) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [312, 21, 296, 302, 41, 116, 305], ⟨areaIndex (3, 4, 6), true, ((mkRat (46307) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [346, 347, 8, 25, 1, 341, 52], ⟨areaIndex (2, 4, 5), true, ((mkRat (130501) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 47, 302, 330, 334, 40, 306], ⟨areaIndex (1, 3, 7), true, ((mkRat (269663) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [339, 47, 34, 330, 340, 40, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (124781) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [346, 17, 8, 32, 1, 41, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (102877) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [343, 17, 116, 41, 302, 359, 59], ⟨areaIndex (5, 6, 7), true, ((mkRat (124937) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 9), [40, 36, 358, 41, 331, 359, 117], ⟨areaIndex (2, 3, 4), true, ((mkRat (243717) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 2 3), [332, 349, 339, 21, 4, 315, 52], ⟨areaIndex (2, 6, 7), true, ((mkRat (25449) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [26, 329, 323], ⟨areaIndex (0, 1, 2), false, ((mkRat (222591) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 345, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (17719) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [315, 364, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (695397) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [343, 8, 61], ⟨areaIndex (0, 3, 7), true, ((mkRat (18503) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [40, 8, 306], ⟨areaIndex (0, 3, 9), true, ((mkRat (95953) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [359, 12, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (288877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [344, 61, 12], ⟨areaIndex (0, 5, 7), false, ((mkRat (530427) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [61, 368, 21], ⟨areaIndex (4, 6, 7), false, ((mkRat (577463) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [47, 61, 338], ⟨areaIndex (0, 4, 9), false, ((mkRat (548777) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [17, 21, 360], ⟨areaIndex (0, 5, 7), true, ((mkRat (310937) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [358, 348, 47], ⟨areaIndex (2, 4, 7), true, ((mkRat (346989) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [40, 350, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (304473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [363, 25, 347, 345, 367, 353, 331], ⟨areaIndex (3, 5, 9), true, ((mkRat (170583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [52, 351, 335, 345, 336, 30, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (8421) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [323, 32, 17, 345, 8, 346, 355], ⟨areaIndex (3, 4, 5), true, ((mkRat (74979) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [323, 32, 17, 345, 337, 330, 317], ⟨areaIndex (4, 5, 9), true, ((mkRat (150817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [59, 377, 12, 335, 59], ⟨areaIndex (0, 3, 5), false, ((mkRat (298831) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [379, 41, 17, 324, 365, 357, 352], ⟨areaIndex (1, 6, 7), true, ((mkRat (64193) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [379, 41, 17, 324, 116, 374, 344], ⟨areaIndex (4, 6, 7), true, ((mkRat (392419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [379, 41, 17, 324, 337, 40, 378], ⟨areaIndex (4, 6, 9), true, ((mkRat (144029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [379, 41, 17, 324, 338, 350, 49], ⟨areaIndex (6, 7, 9), true, ((mkRat (131907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [61, 344, 372, 12, 1, 365], ⟨areaIndex (0, 1, 5), true, ((mkRat (19511) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, true⟩, [61, 344, 372, 12, 57, 58], ⟨areaIndex (0, 2, 5), false, ((mkRat (292441) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [61, 344, 372, 12, 59, 374], ⟨areaIndex (3, 4, 5), false, ((mkRat (135993) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 4, 7, false⟩, [61, 344, 372, 12, 61], ⟨areaIndex (4, 5, 7), false, ((mkRat (555403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 6, 7, true⟩, [61, 344, 372, 12, 21, 370], ⟨areaIndex (5, 6, 7), false, ((mkRat (896) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [61, 381, 21, 368, 53, 55], ⟨areaIndex (0, 1, 6), false, ((mkRat (532483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [61, 381, 21, 368, 8, 366], ⟨areaIndex (0, 3, 6), true, ((mkRat (68587) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [61, 381, 21, 368, 61], ⟨areaIndex (0, 4, 6), false, ((mkRat (473921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [61, 47, 338, 337, 7, 373], ⟨areaIndex (2, 7, 9), true, ((mkRat (5191) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [61, 47, 338, 337, 366, 374], ⟨areaIndex (3, 7, 9), true, ((mkRat (29681) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [369, 360, 21, 17, 4, 341, 34], ⟨areaIndex (2, 3, 6), true, ((mkRat (132503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [64, 41, 36, 394, 56, 385], ⟨areaIndex (0, 2, 6), false, ((mkRat (11213) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [65, 50, 43, 375, 346, 28, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (643) 6250))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [387, 49, 47, 378, 361, 341, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (155963) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [32, 384, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (56711) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [380, 398, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (8719) 12500))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [41, 390, 17], ⟨areaIndex (0, 3, 5), true, ((mkRat (161587) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [376, 12, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (17721) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [378, 12, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (336817) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [21, 22, 383], ⟨areaIndex (0, 7, 9), true, ((mkRat (317907) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [394, 26, 354], ⟨areaIndex (1, 2, 3), true, ((mkRat (104383) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [362, 26, 380], ⟨areaIndex (1, 2, 7), true, ((mkRat (515761) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [394, 36, 41], ⟨areaIndex (2, 3, 5), true, ((mkRat (318503) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [358, 392, 47], ⟨areaIndex (2, 4, 7), true, ((mkRat (86889) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [40, 393, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (76181) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [47, 378, 49], ⟨areaIndex (4, 5, 7), true, ((mkRat (336817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [12, 399, 1, 372, 61], ⟨areaIndex (0, 1, 5), true, ((mkRat (97761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [40, 1, 396, 8, 371], ⟨areaIndex (1, 3, 4), true, ((mkRat (173289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [406, 12, 356, 400, 386], ⟨areaIndex (0, 2, 5), true, ((mkRat (131983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [407, 403, 47, 7, 61], ⟨areaIndex (2, 7, 9), true, ((mkRat (130087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [40, 403, 47, 367, 371], ⟨areaIndex (3, 7, 9), true, ((mkRat (59459) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [41, 1, 32, 8, 354, 12, 391], ⟨areaIndex (1, 3, 5), true, ((mkRat (8833) 40000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [32, 116, 360, 1, 380, 12, 391], ⟨areaIndex (1, 5, 7), true, ((mkRat (124543) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [411, 403, 40, 399, 396, 366, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (72443) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [415, 21, 41, 399, 32, 366, 369], ⟨areaIndex (1, 3, 6), true, ((mkRat (38691) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [377, 21, 359, 366, 41, 116, 369], ⟨areaIndex (3, 4, 6), true, ((mkRat (116421) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [411, 412, 8, 25, 1, 406, 52], ⟨areaIndex (2, 4, 5), true, ((mkRat (65319) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 47, 366, 396, 399, 40, 371], ⟨areaIndex (1, 3, 7), true, ((mkRat (270657) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [404, 47, 34, 396, 405, 40, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (25099) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [411, 17, 8, 32, 1, 41, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (102911) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [408, 17, 116, 41, 366, 423, 59], ⟨areaIndex (5, 6, 7), true, ((mkRat (62569) 500000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [408, 36, 407, 41, 34, 423, 388], ⟨areaIndex (2, 3, 4), true, ((mkRat (30619) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [26, 395, 389], ⟨areaIndex (0, 1, 2), false, ((mkRat (888003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 410, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (283761) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [380, 427, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (348863) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [408, 8, 61], ⟨areaIndex (0, 3, 7), true, ((mkRat (92833) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [40, 8, 371], ⟨areaIndex (0, 3, 9), true, ((mkRat (48063) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [423, 12, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (288911) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [409, 61, 12], ⟨areaIndex (0, 5, 7), false, ((mkRat (529523) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [61, 431, 21], ⟨areaIndex (4, 6, 7), false, ((mkRat (577429) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [47, 61, 403], ⟨areaIndex (0, 4, 9), false, ((mkRat (548433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [17, 21, 424], ⟨areaIndex (0, 5, 7), true, ((mkRat (155569) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [422, 413, 47], ⟨areaIndex (2, 4, 7), true, ((mkRat (174291) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [40, 414, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (152459) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [426, 25, 412, 410, 430, 417, 397], ⟨areaIndex (3, 5, 9), true, ((mkRat (107) 625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [52, 415, 400, 410, 401, 30, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (168911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [389, 32, 17, 410, 8, 411, 419], ⟨areaIndex (3, 4, 5), true, ((mkRat (60143) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [389, 32, 17, 410, 402, 396, 382], ⟨areaIndex (4, 5, 9), true, ((mkRat (37823) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [59, 440, 12, 400, 59], ⟨areaIndex (0, 3, 5), false, ((mkRat (596863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [442, 41, 17, 390, 428, 421, 416], ⟨areaIndex (1, 6, 7), true, ((mkRat (322351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [442, 41, 17, 390, 116, 437, 409], ⟨areaIndex (4, 6, 7), true, ((mkRat (393039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [442, 41, 17, 390, 402, 40, 441], ⟨areaIndex (4, 6, 9), true, ((mkRat (144387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [442, 41, 17, 390, 403, 414, 49], ⟨areaIndex (6, 7, 9), true, ((mkRat (66041) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [61, 409, 435, 12, 1, 428], ⟨areaIndex (0, 1, 5), true, ((mkRat (97801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, true⟩, [61, 409, 435, 12, 57, 58], ⟨areaIndex (0, 2, 5), false, ((mkRat (584017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [61, 409, 435, 12, 59, 437], ⟨areaIndex (3, 4, 5), false, ((mkRat (543721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 4, 7, false⟩, [61, 409, 435, 12, 61], ⟨areaIndex (4, 5, 7), false, ((mkRat (277601) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 6, 7, true⟩, [61, 409, 435, 12, 21, 433], ⟨areaIndex (5, 6, 7), false, ((mkRat (28607) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [61, 444, 21, 431, 53, 55], ⟨areaIndex (0, 1, 6), false, ((mkRat (531837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [61, 444, 21, 431, 8, 429], ⟨areaIndex (0, 3, 6), true, ((mkRat (34343) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [61, 444, 21, 431, 61], ⟨areaIndex (0, 4, 6), false, ((mkRat (473301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [61, 47, 403, 402, 7, 436], ⟨areaIndex (2, 7, 9), true, ((mkRat (130427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [61, 47, 403, 402, 429, 437], ⟨areaIndex (3, 7, 9), true, ((mkRat (59521) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [432, 424, 21, 17, 4, 406, 34], ⟨areaIndex (2, 3, 6), true, ((mkRat (26521) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [64, 41, 36, 457, 56, 448], ⟨areaIndex (0, 2, 6), false, ((mkRat (447949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [65, 50, 43, 438, 411, 28, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (25731) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [450, 49, 47, 441, 425, 406, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (78113) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [32, 447, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (283801) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [443, 461, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (43697) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [41, 453, 17], ⟨areaIndex (0, 3, 5), true, ((mkRat (80843) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [439, 12, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (354911) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [441, 12, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (84323) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [21, 22, 446], ⟨areaIndex (0, 7, 9), true, ((mkRat (159041) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [457, 36, 41], ⟨areaIndex (2, 3, 5), true, ((mkRat (63721) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [422, 455, 47], ⟨areaIndex (2, 4, 7), true, ((mkRat (174461) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [40, 456, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (152521) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [47, 441, 49], ⟨areaIndex (4, 5, 7), true, ((mkRat (84323) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [12, 462, 1, 435, 61], ⟨areaIndex (0, 1, 5), true, ((mkRat (97939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [40, 1, 459, 8, 434], ⟨areaIndex (1, 3, 4), true, ((mkRat (34693) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [467, 12, 420, 463, 449], ⟨areaIndex (0, 2, 5), true, ((mkRat (13219) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [40, 466, 47, 430, 434], ⟨areaIndex (3, 7, 9), true, ((mkRat (5957) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [41, 1, 32, 8, 418, 12, 454], ⟨areaIndex (1, 3, 5), true, ((mkRat (44279) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [32, 116, 424, 1, 443, 12, 454], ⟨areaIndex (1, 5, 7), true, ((mkRat (62431) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [472, 466, 40, 462, 459, 429, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (145211) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [475, 21, 41, 462, 32, 429, 432], ⟨areaIndex (1, 3, 6), true, ((mkRat (194283) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [440, 21, 423, 429, 41, 116, 432], ⟨areaIndex (3, 4, 6), true, ((mkRat (46703) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [472, 473, 8, 25, 1, 467, 52], ⟨areaIndex (2, 4, 5), true, ((mkRat (65353) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 47, 429, 459, 462, 40, 434], ⟨areaIndex (1, 3, 7), true, ((mkRat (135619) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [472, 17, 8, 32, 1, 41, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (102927) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [469, 17, 116, 41, 429, 482, 59], ⟨areaIndex (5, 6, 7), true, ((mkRat (125237) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [469, 36, 468, 41, 34, 482, 451], ⟨areaIndex (2, 3, 4), true, ((mkRat (246061) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [26, 458, 452], ⟨areaIndex (0, 1, 2), false, ((mkRat (443393) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 471, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (283939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [443, 486, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (69929) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [469, 8, 61], ⟨areaIndex (0, 3, 7), true, ((mkRat (2906) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [40, 8, 434], ⟨areaIndex (0, 3, 9), true, ((mkRat (24053) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [482, 12, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (288927) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [470, 61, 12], ⟨areaIndex (0, 5, 7), false, ((mkRat (66131) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [47, 61, 466], ⟨areaIndex (0, 4, 9), false, ((mkRat (274129) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [17, 21, 483], ⟨areaIndex (0, 5, 7), true, ((mkRat (311237) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [40, 474, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (15257) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [485, 25, 473, 471, 489, 477, 460], ⟨areaIndex (3, 5, 9), true, ((mkRat (171559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [52, 475, 463, 471, 464, 30, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (84601) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [452, 32, 17, 471, 8, 472, 479], ⟨areaIndex (3, 4, 5), true, ((mkRat (150563) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [452, 32, 17, 471, 465, 459, 445], ⟨areaIndex (4, 5, 9), true, ((mkRat (75771) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [59, 497, 12, 463, 59], ⟨areaIndex (0, 3, 5), false, ((mkRat (149113) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [499, 41, 17, 453, 487, 481, 476], ⟨areaIndex (1, 6, 7), true, ((mkRat (12927) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [499, 41, 17, 453, 116, 494, 470], ⟨areaIndex (4, 6, 7), true, ((mkRat (98339) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [499, 41, 17, 453, 465, 40, 498], ⟨areaIndex (4, 6, 9), true, ((mkRat (144573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [499, 41, 17, 453, 466, 474, 49], ⟨areaIndex (6, 7, 9), true, ((mkRat (132171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [61, 470, 493, 12, 1, 487], ⟨areaIndex (0, 1, 5), true, ((mkRat (48981) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, true⟩, [61, 470, 493, 12, 57, 58], ⟨areaIndex (0, 2, 5), false, ((mkRat (291781) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [61, 470, 493, 12, 59, 494], ⟨areaIndex (3, 4, 5), false, ((mkRat (271799) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 4, 7, false⟩, [61, 470, 493, 12, 61], ⟨areaIndex (4, 5, 7), false, ((mkRat (555103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [61, 501, 21, 490, 53, 55], ⟨areaIndex (0, 1, 6), false, ((mkRat (265753) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [61, 501, 21, 490, 8, 488], ⟨areaIndex (0, 3, 6), true, ((mkRat (137471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [61, 501, 21, 490, 61], ⟨areaIndex (0, 4, 6), false, ((mkRat (59123) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [61, 47, 466, 465, 488, 494], ⟨areaIndex (3, 7, 9), true, ((mkRat (59601) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [491, 483, 21, 17, 4, 467, 34], ⟨areaIndex (2, 3, 6), true, ((mkRat (66329) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [64, 41, 36, 512, 56, 505], ⟨areaIndex (0, 2, 6), false, ((mkRat (447649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [65, 50, 43, 495, 472, 28, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (51473) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [507, 49, 47, 498, 484, 467, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (3911) 25000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [32, 504, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (141981) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [500, 516, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (700137) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [41, 509, 17], ⟨areaIndex (0, 3, 5), true, ((mkRat (323471) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [496, 12, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (177601) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [498, 12, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (168771) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [21, 22, 503], ⟨areaIndex (0, 7, 9), true, ((mkRat (318171) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [512, 36, 41], ⟨areaIndex (2, 3, 5), true, ((mkRat (159329) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [40, 511, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (152601) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [47, 498, 49], ⟨areaIndex (4, 5, 7), true, ((mkRat (168771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [12, 517, 1, 493, 61], ⟨areaIndex (0, 1, 5), true, ((mkRat (24511) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [40, 1, 514, 8, 492], ⟨areaIndex (1, 3, 4), true, ((mkRat (86777) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [522, 12, 480, 518, 506], ⟨areaIndex (0, 2, 5), true, ((mkRat (66147) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [523, 521, 47, 488, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (119251) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [41, 1, 32, 8, 478, 12, 510], ⟨areaIndex (1, 3, 5), true, ((mkRat (110853) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [32, 116, 483, 1, 500, 12, 510], ⟨areaIndex (1, 5, 7), true, ((mkRat (250073) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [526, 521, 40, 517, 514, 488, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (14539) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [529, 21, 41, 517, 32, 488, 491], ⟨areaIndex (1, 3, 6), true, ((mkRat (97371) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [497, 21, 482, 488, 41, 116, 491], ⟨areaIndex (3, 4, 6), true, ((mkRat (29233) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [526, 527, 8, 25, 1, 522, 52], ⟨areaIndex (2, 4, 5), true, ((mkRat (130741) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 47, 488, 514, 517, 40, 492], ⟨areaIndex (1, 3, 7), true, ((mkRat (271559) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [526, 17, 8, 32, 1, 41, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (20587) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [523, 17, 116, 41, 488, 536, 59], ⟨areaIndex (5, 6, 7), true, ((mkRat (62643) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [26, 513, 508], ⟨areaIndex (0, 1, 2), false, ((mkRat (177231) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 525, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (71011) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [500, 539, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (700219) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [523, 8, 61], ⟨areaIndex (0, 3, 7), true, ((mkRat (5817) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [40, 8, 492], ⟨areaIndex (0, 3, 9), true, ((mkRat (385023) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [536, 12, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (57787) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [524, 61, 12], ⟨areaIndex (0, 5, 7), false, ((mkRat (264399) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [47, 61, 521], ⟨areaIndex (0, 4, 9), false, ((mkRat (548169) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [17, 21, 537], ⟨areaIndex (0, 5, 7), true, ((mkRat (155643) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [40, 528, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (305251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [538, 25, 527, 525, 542, 531, 515], ⟨areaIndex (3, 5, 9), true, ((mkRat (171761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [52, 529, 518, 525, 519, 30, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (169367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [508, 32, 17, 525, 8, 526, 533], ⟨areaIndex (3, 4, 5), true, ((mkRat (301339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [508, 32, 17, 525, 520, 514, 502], ⟨areaIndex (4, 5, 9), true, ((mkRat (151673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [59, 550, 12, 518, 59], ⟨areaIndex (0, 3, 5), false, ((mkRat (596239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [552, 41, 17, 509, 540, 535, 530], ⟨areaIndex (1, 6, 7), true, ((mkRat (323637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [552, 41, 17, 509, 116, 547, 524], ⟨areaIndex (4, 6, 7), true, ((mkRat (393519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [552, 41, 17, 509, 521, 528, 49], ⟨areaIndex (6, 7, 9), true, ((mkRat (16527) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [61, 524, 546, 12, 1, 540], ⟨areaIndex (0, 1, 5), true, ((mkRat (98057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [61, 524, 546, 12, 59, 547], ⟨areaIndex (3, 4, 5), false, ((mkRat (33971) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [61, 554, 21, 543, 53, 55], ⟨areaIndex (0, 1, 6), false, ((mkRat (66417) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [61, 554, 21, 543, 8, 541], ⟨areaIndex (0, 3, 6), true, ((mkRat (137521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [61, 554, 21, 543, 61], ⟨areaIndex (0, 4, 6), false, ((mkRat (472821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [61, 47, 521, 520, 541, 547], ⟨areaIndex (3, 7, 9), true, ((mkRat (119283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [544, 537, 21, 17, 4, 522, 34], ⟨areaIndex (2, 3, 6), true, ((mkRat (66343) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [65, 50, 43, 548, 526, 28, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (102957) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [32, 556, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (284057) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [553, 564, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (350347) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [41, 559, 17], ⟨areaIndex (0, 3, 5), true, ((mkRat (323521) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [549, 12, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (355367) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [551, 12, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (337673) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [21, 22, 555], ⟨areaIndex (0, 7, 9), true, ((mkRat (39777) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [562, 36, 41], ⟨areaIndex (2, 3, 5), true, ((mkRat (159343) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [40, 561, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (305283) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [47, 551, 49], ⟨areaIndex (4, 5, 7), true, ((mkRat (337673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [12, 565, 1, 546, 61], ⟨areaIndex (0, 1, 5), true, ((mkRat (98103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [40, 1, 563, 8, 545], ⟨areaIndex (1, 3, 4), true, ((mkRat (173599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [570, 12, 534, 566, 557], ⟨areaIndex (0, 2, 5), true, ((mkRat (66173) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [571, 569, 47, 541, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (29827) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [41, 1, 32, 8, 532, 12, 560], ⟨areaIndex (1, 3, 5), true, ((mkRat (13867) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [32, 116, 537, 1, 553, 12, 560], ⟨areaIndex (1, 5, 7), true, ((mkRat (250259) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [577, 21, 41, 565, 32, 541, 544], ⟨areaIndex (1, 3, 6), true, ((mkRat (194989) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [550, 21, 536, 541, 41, 116, 544], ⟨areaIndex (3, 4, 6), true, ((mkRat (117023) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [574, 575, 8, 25, 1, 570, 52], ⟨areaIndex (2, 4, 5), true, ((mkRat (130759) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 47, 541, 563, 565, 40, 545], ⟨areaIndex (1, 3, 7), true, ((mkRat (271731) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [574, 17, 8, 32, 1, 41, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (102939) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [571, 17, 116, 41, 541, 583, 59], ⟨areaIndex (5, 6, 7), true, ((mkRat (125311) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 573, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (284103) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [553, 585, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (35037) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [581, 575, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (71221) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [571, 8, 61], ⟨areaIndex (0, 3, 7), true, ((mkRat (7449) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [583, 12, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (288939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [17, 21, 584], ⟨areaIndex (0, 5, 7), true, ((mkRat (311311) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [562, 26, 579], ⟨areaIndex (1, 2, 3), true, ((mkRat (16827) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [40, 576, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (76327) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [558, 32, 17, 573, 8, 574, 580], ⟨areaIndex (3, 4, 5), true, ((mkRat (301449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [59, 593, 12, 566, 59], ⟨areaIndex (0, 3, 5), false, ((mkRat (596129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [594, 41, 17, 559, 586, 582, 578], ⟨areaIndex (1, 6, 7), true, ((mkRat (161943) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [594, 41, 17, 559, 116, 592, 572], ⟨areaIndex (4, 6, 7), true, ((mkRat (393603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [61, 596, 21, 589, 61], ⟨areaIndex (0, 4, 6), false, ((mkRat (472737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [61, 47, 569, 568, 588, 592], ⟨areaIndex (3, 7, 9), true, ((mkRat (29831) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 587 (0, 2, 4) true, [((mkRat (-71221) 200000), []), (1, [1])]⟩,
    ⟨.endpoint 11 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 23 (0, 7, 8) true, [((mkRat (-347) 500), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 586 (0, 1, 7) false, [((mkRat (-35037) 50000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 567 (0, 4, 8) false, [((mkRat (-355367) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 34 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 592 (3, 4, 7) false, [((mkRat (-326327) 250000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 39 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 30 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 25 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 585 (0, 1, 6) false, [((mkRat (-284103) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 598 (3, 7, 9) true, [((mkRat (-29831) 250000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 48 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 43 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 41 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 590 (0, 5, 7) false, [((mkRat (-311311) 1000000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 21 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 597 (0, 4, 6) false, [((mkRat (472737) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 568 (0, 4, 9) false, [((mkRat (-337673) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 595 (1, 6, 7) true, [((mkRat (-161943) 500000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 596 (4, 6, 7) true, [((mkRat (-393603) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 577 (1, 3, 5) false, [((mkRat (-13867) 62500), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 49 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 8, 4, 1) [5] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.relation (.quad (0, 7, 8, 4) [5, 6, 9] false), [((mkRat (-93) 91), []), (-1, [3, 11]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.relation (.quad (0, 7, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (-1, [4, 11]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [((mkRat (-365211) 500000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [8])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 570 (2, 3, 5) true, [((mkRat (-159343) 500000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 12 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 591 (1, 2, 3) true, [((mkRat (-16827) 40000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩],
    [⟨0, 1, true, ((mkRat (71221) 200000))⟩,
    ⟨1, 11, true, ((mkRat (91961) 125000))⟩,
    ⟨2, 8, true, ((mkRat (436953) 500000))⟩,
    ⟨2, 9, false, ((mkRat (743647) 1000000))⟩,
    ⟨2, 10, false, ((mkRat (69989) 100000))⟩,
    ⟨2, 11, true, ((mkRat (436953) 500000))⟩,
    ⟨3, 0, true, ((mkRat (35037) 50000))⟩,
    ⟨4, 3, false, ((mkRat (197117) 500000))⟩,
    ⟨4, 10, true, ((mkRat (2729) 6250))⟩,
    ⟨5, 1, false, ((mkRat (876161) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (218963) 500000))⟩,
    ⟨7, 3, false, ((mkRat (194719) 500000))⟩,
    ⟨8, 0, false, ((mkRat (866083) 1000000))⟩,
    ⟨9, 1, true, ((mkRat (203203) 500000))⟩,
    ⟨9, 5, false, ((mkRat (317163) 500000))⟩,
    ⟨10, 6, true, ((mkRat (10251) 31250))⟩,
    ⟨11, 12, false, ((mkRat (407117) 500000))⟩,
    ⟨12, 13, false, ((mkRat (21169) 25000))⟩,
    ⟨13, 12, false, ((mkRat (798761) 1000000))⟩,
    ⟨14, 7, false, ((mkRat (65691) 125000))⟩,
    ⟨15, 5, true, ((mkRat (4587) 12500))⟩,
    ⟨16, 7, true, ((mkRat (236653) 1000000))⟩,
    ⟨17, 6, false, ((mkRat (338699) 500000))⟩,
    ⟨18, 12, true, ((mkRat (47943) 125000))⟩,
    ⟨19, 7, false, ((mkRat (100407) 200000))⟩,
    ⟨20, 7, false, ((mkRat (49961) 100000))⟩,
    ⟨21, 5, false, ((mkRat (146323) 250000))⟩,
    ⟨22, 13, true, ((mkRat (123587) 250000))⟩,
    ⟨23, 1, false, ((mkRat (866083) 1000000))⟩,
    ⟨24, 10, true, ((mkRat (449727) 1000000))⟩,
    ⟨25, 3, false, ((mkRat (92853) 250000))⟩,
    ⟨26, 4, false, ((mkRat (17957) 50000))⟩,
    ⟨27, 4, false, ((mkRat (40539) 125000))⟩,
    ⟨28, 2, true, ((mkRat (5369) 50000))⟩,
    ⟨2, 8, true, ((mkRat (890947) 1000000))⟩,
    ⟨2, 9, false, ((mkRat (680413) 1000000))⟩,
    ⟨2, 10, false, ((mkRat (698749) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (890947) 1000000))⟩,
    ⟨29, 3, true, ((mkRat (5369) 50000))⟩,
    ⟨5, 1, false, ((mkRat (858141) 1000000))⟩,
    ⟨6, 2, false, ((mkRat (169189) 500000))⟩,
    ⟨6, 9, true, ((mkRat (89883) 200000))⟩,
    ⟨8, 0, false, ((mkRat (43127) 50000))⟩,
    ⟨9, 1, true, ((mkRat (204413) 500000))⟩,
    ⟨30, 5, true, ((mkRat (377803) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (329379) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (98971) 125000))⟩,
    ⟨12, 13, false, ((mkRat (421369) 500000))⟩,
    ⟨13, 12, false, ((mkRat (39421) 50000))⟩,
    ⟨14, 7, false, ((mkRat (445803) 1000000))⟩,
    ⟨31, 4, true, ((mkRat (2087) 15625))⟩,
    ⟨16, 7, true, ((mkRat (241027) 1000000))⟩,
    ⟨17, 6, false, ((mkRat (319157) 500000))⟩,
    ⟨18, 12, true, ((mkRat (97689) 250000))⟩,
    ⟨21, 5, false, ((mkRat (570657) 1000000))⟩,
    ⟨22, 13, true, ((mkRat (126599) 250000))⟩,
    ⟨24, 10, true, ((mkRat (9041) 20000))⟩,
    ⟨25, 3, false, ((mkRat (362743) 1000000))⟩,
    ⟨27, 4, false, ((mkRat (156779) 500000))⟩,
    ⟨28, 2, true, ((mkRat (108373) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (448579) 500000))⟩,
    ⟨2, 9, false, ((mkRat (676917) 1000000))⟩,
    ⟨2, 10, false, ((mkRat (340443) 500000))⟩,
    ⟨2, 11, true, ((mkRat (448579) 500000))⟩,
    ⟨29, 3, true, ((mkRat (107821) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (214007) 250000))⟩,
    ⟨32, 1, false, ((mkRat (421497) 500000))⟩,
    ⟨6, 2, false, ((mkRat (334713) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (450577) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (171413) 200000))⟩,
    ⟨9, 1, true, ((mkRat (108227) 250000))⟩,
    ⟨30, 5, true, ((mkRat (192643) 500000))⟩,
    ⟨10, 6, true, ((mkRat (331483) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (167543) 200000))⟩,
    ⟨13, 12, false, ((mkRat (777861) 1000000))⟩,
    ⟨14, 7, false, ((mkRat (85803) 200000))⟩,
    ⟨31, 4, true, ((mkRat (134541) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (121179) 500000))⟩,
    ⟨17, 6, false, ((mkRat (15709) 25000))⟩,
    ⟨18, 12, true, ((mkRat (392273) 1000000))⟩,
    ⟨21, 5, false, ((mkRat (141229) 250000))⟩,
    ⟨22, 13, true, ((mkRat (256093) 500000))⟩,
    ⟨24, 10, true, ((mkRat (226661) 500000))⟩,
    ⟨25, 3, false, ((mkRat (352117) 1000000))⟩,
    ⟨27, 4, false, ((mkRat (309839) 1000000))⟩],
    [((mkRat (35037) 50000), (mkRat (171413) 200000)), ((mkRat (108227) 250000), (mkRat (421497) 500000)), ((mkRat (108373) 1000000), (mkRat (334713) 1000000)), ((mkRat (107821) 1000000), (mkRat (352117) 1000000)), ((mkRat (134541) 1000000), (mkRat (309839) 1000000)), ((mkRat (192643) 500000), (mkRat (141229) 250000)), ((mkRat (331483) 1000000), (mkRat (15709) 25000)), ((mkRat (121179) 500000), (mkRat (85803) 200000)), ((mkRat (448579) 500000), 1), ((mkRat (450577) 1000000), (mkRat (676917) 1000000)), ((mkRat (226661) 500000), (mkRat (340443) 500000)), ((mkRat (448579) 500000), 1), ((mkRat (392273) 1000000), (mkRat (777861) 1000000)), ((mkRat (256093) 500000), (mkRat (167543) 200000))]⟩⟩

def bittt_node_rmpppmmmmmppmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-251825811107) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-36083905049) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-19459861469) 200000000000)),
    .box (0, 7, 9) true ((mkRat (67035567149) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-45472531019) 1000000000000)),
    .box (1, 3, 5) false ((mkRat (47714398913) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-8869066887) 200000000000)),
    .box (1, 5, 8) true ((mkRat (-43999140733) 500000000000)),
    .box (1, 5, 9) true ((mkRat (2570647427) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-8658783487) 100000000000)),
    .box (1, 6, 8) true ((mkRat (-23536018543) 125000000000)),
    .box (1, 6, 9) true ((mkRat (4879571079) 100000000000)),
    .box (1, 8, 9) false ((mkRat (2026860217) 125000000000)),
    .box (2, 4, 5) true ((mkRat (15144461923) 250000000000)),
    .box (2, 5, 7) false ((mkRat (-234321086313) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-59138783153) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-9227511197) 500000000000)),
    .box (2, 6, 7) false ((mkRat (1236879999) 62500000000)),
    .box (2, 7, 9) true ((mkRat (-4277800599) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-832192419) 4000000000)),
    .box (3, 5, 8) false ((mkRat (-262330688011) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (4353908857) 250000000000)),
    .box (3, 6, 8) false ((mkRat (-29464032531) 250000000000)),
    .box (3, 6, 9) false ((mkRat (22394868707) 500000000000)),
    .box (4, 5, 6) true ((mkRat (13936390987) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-116217281847) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-12166159167) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-39858994399) 250000000000)),
    .box (5, 6, 7) true ((mkRat (5753378393) 200000000000)),
    .box (5, 6, 8) true ((mkRat (1029311339) 200000000000)),
    .box (5, 6, 9) true ((mkRat (8859755219) 500000000000)),
    .box (6, 7, 9) true ((mkRat (63610243531) 1000000000000)),
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .capacity ⟨(0, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (504294919843) 1000000000000)),
    .mesh (0, 4, 7, 9, 5, 6) true],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (35037) 50000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (4713913017) 50000000000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 1, 8) false, ((mkRat (7941521457) 25000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (108227) 250000))),
    (.floor (0, 2, 5) true, ((mkRat (20849173961) 125000000000))),
    (.floor (0, 2, 6) true, ((mkRat (13114839633) 125000000000))),
    (.floor (0, 2, 7) true, ((mkRat (48764596979) 250000000000))),
    (.floor (0, 3, 4) true, ((mkRat (882141862579) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (281578858793) 1000000000000))),
    (.floor (0, 3, 7) true, ((mkRat (14483) 125000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (30857462069) 200000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (12453469687) 62500000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 4, 7) false, ((mkRat (73829508119) 500000000000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (832192419) 4000000000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (72250065261) 100000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (171413) 200000))),
    (.cap (0, 1, 4) false .box, ((mkRat (60357431321) 200000000000))),
    (.cap (0, 1, 6) false .box, ((mkRat (2692726817) 5000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (171413) 200000))),
    (.cap (0, 2, 3) true .box, ((mkRat (141080525361) 500000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (988315114767) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (550335388207) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (475436067447) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (951418337283) 1000000000000))),
    (.cap (0, 5, 7) false .box, ((mkRat (504294919843) 1000000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (2464588439) 3906250000))),
    (.cap (1, 3, 7) true .box, ((mkRat (17767) 31250))),
    (.cap (1, 4, 7) false .box, ((mkRat (387346645071) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (675902845031) 1000000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (420226657943) 1000000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (787148916779) 1000000000000))),
    (.cap (2, 5, 9) false .box, ((mkRat (568386871857) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (15851344293) 31250000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (102192045351) 200000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (683299796711) 1000000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [25, 7, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (354071) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [33, 2, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (140139) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [58, 44, 20], ⟨areaIndex (0, 4, 6), false, ((mkRat (579419) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [58, 45, 23], ⟨areaIndex (0, 4, 9), false, ((mkRat (579419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [14, 3, 1, 18, 58], ⟨areaIndex (0, 1, 5), true, ((mkRat (95109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [10, 20, 12, 15, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (24041) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [28, 74, 33, 0, 52], ⟨areaIndex (1, 3, 5), true, ((mkRat (137433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [41, 0, 76, 75, 56], ⟨areaIndex (1, 3, 6), true, ((mkRat (74217) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [35, 10, 38, 5, 63], ⟨areaIndex (0, 3, 7), true, ((mkRat (31953) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [35, 37, 34, 38, 63], ⟨areaIndex (3, 5, 7), true, ((mkRat (8987) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [40, 16, 45, 10, 67], ⟨areaIndex (0, 4, 9), true, ((mkRat (312627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [38, 3, 30, 78, 58], ⟨areaIndex (1, 3, 7), true, ((mkRat (57077) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 4⟩), [35, 16, 38, 9, 65], ⟨areaIndex (0, 3, 7), true, ((mkRat (41593) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [38, 23, 45, 82, 58], ⟨areaIndex (3, 7, 9), true, ((mkRat (49039) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [41, 1, 33, 10, 77, 14, 72], ⟨areaIndex (1, 3, 5), true, ((mkRat (9017) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 8), [27, 22, 39, 3, 31, 82, 58], ⟨areaIndex (1, 3, 8), true, ((mkRat (1141) 3125))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [27, 23, 40, 3, 32, 82, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (142531) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [84, 20, 41, 3, 33, 82, 59], ⟨areaIndex (1, 3, 6), true, ((mkRat (191923) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [34, 20, 41, 9, 36, 82, 59], ⟨areaIndex (2, 3, 6), true, ((mkRat (23621) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [11, 26, 41, 70, 75, 25, 60], ⟨areaIndex (0, 5, 6), true, ((mkRat (111413) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [20, 86, 23, 87, 21, 81, 50], ⟨areaIndex (6, 7, 9), true, ((mkRat (25679) 250000))⟩⟩,
    ⟨.relation (.six 1 4 2 3 5 6), [41, 24, 36, 27, 88, 29, 64], ⟨areaIndex (1, 4, 6), true, ((mkRat (104379) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [38, 74, 16, 84, 82, 29, 55], ⟨areaIndex (1, 5, 7), true, ((mkRat (192679) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [38, 71, 16, 87, 82, 91, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (256513) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 2 6 7), [8, 79, 20, 34, 9, 41, 56], ⟨areaIndex (2, 6, 7), true, ((mkRat (107523) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 45, 82, 32, 3, 40, 73], ⟨areaIndex (1, 3, 7), true, ((mkRat (250567) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [27, 89, 10, 33, 1, 41, 50], ⟨areaIndex (4, 5, 6), true, ((mkRat (65857) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 8), [85, 89, 13, 33, 4, 41, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (78619) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [38, 89, 16, 41, 82, 96, 55], ⟨areaIndex (5, 6, 7), true, ((mkRat (32767) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [33, 74, 89], ⟨areaIndex (0, 1, 6), true, ((mkRat (149761) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [93, 53, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (15861) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [38, 10, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (209723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [40, 10, 73], ⟨areaIndex (0, 3, 9), true, ((mkRat (197861) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [96, 14, 89], ⟨areaIndex (0, 4, 6), true, ((mkRat (336127) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [89, 20, 98], ⟨areaIndex (0, 5, 7), true, ((mkRat (335481) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [20, 21, 90], ⟨areaIndex (0, 7, 9), true, ((mkRat (72179) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [88, 36, 41], ⟨areaIndex (2, 3, 5), true, ((mkRat (60821) 200000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [36, 94, 98], ⟨areaIndex (2, 5, 7), true, ((mkRat (331591) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [40, 83, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (142039) 500000))⟩⟩,
    ⟨.relation (.quad (0, 7, 4, 1) [5, 6, 9] true), [53], ⟨areaIndex (1, 4, 7), true, ((mkRat (164913) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 5) true)) ⟨areaIndex (2, 3, 5), areaIndex (2, 5, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [106, 66], ⟨areaIndex (2, 3, 9), true, ((mkRat (135141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [49, 25, 7, 74, 102, 86, 110], ⟨areaIndex (3, 5, 9), true, ((mkRat (42597) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [50, 87, 75, 99, 16, 109, 108], ⟨areaIndex (4, 6, 7), true, ((mkRat (353923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [50, 87, 75, 99, 80, 32, 40], ⟨areaIndex (4, 6, 9), true, ((mkRat (142181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [100, 33, 89, 74, 16, 109, 112], ⟨areaIndex (4, 5, 7), true, ((mkRat (160457) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [100, 33, 89, 74, 80, 32, 113], ⟨areaIndex (4, 5, 9), true, ((mkRat (71229) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [53, 93, 20, 99, 0, 101], ⟨areaIndex (0, 3, 6), true, ((mkRat (149329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [56, 41, 89, 116, 3, 95, 92], ⟨areaIndex (1, 6, 7), true, ((mkRat (57823) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [56, 41, 89, 116, 16, 108, 114], ⟨areaIndex (4, 6, 7), true, ((mkRat (48143) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [56, 41, 89, 116, 105, 83, 47], ⟨areaIndex (6, 7, 9), true, ((mkRat (127101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [58, 114, 104, 14, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (10063) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [58, 114, 104, 14, 6, 9], ⟨areaIndex (0, 2, 5), true, ((mkRat (34343) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [58, 118, 20, 103, 51, 53], ⟨areaIndex (0, 1, 6), false, ((mkRat (455839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [58, 118, 20, 103, 10, 101], ⟨areaIndex (0, 3, 6), true, ((mkRat (160321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [58, 118, 20, 103, 58], ⟨areaIndex (0, 4, 6), false, ((mkRat (18931) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [58, 118, 20, 103, 59, 114], ⟨areaIndex (5, 6, 7), false, ((mkRat (24547) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [58, 45, 105, 80, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (569703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [58, 45, 105, 80, 101, 108], ⟨areaIndex (3, 7, 9), true, ((mkRat (53353) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [59, 98, 20, 89, 5, 106, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (131931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 7, false⟩, [59, 98, 20, 89, 9, 107], ⟨areaIndex (2, 6, 7), true, ((mkRat (111847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [64, 41, 36, 128, 6, 10, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (342869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [64, 41, 36, 128, 24, 27, 29], ⟨areaIndex (1, 4, 6), true, ((mkRat (65039) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [67, 45, 127, 40, 84, 29, 92], ⟨areaIndex (1, 5, 9), true, ((mkRat (15911) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [68, 46, 43, 40, 41, 96, 97], ⟨areaIndex (5, 6, 9), true, ((mkRat (55869) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [69, 48, 43, 111, 27, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (107461) 1000000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [14], ⟨areaIndex (0, 4, 7), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [25, 121, 120], ⟨areaIndex (0, 1, 2), true, ((mkRat (73069) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [33, 120, 89], ⟨areaIndex (0, 1, 6), true, ((mkRat (305043) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [41, 123, 89], ⟨areaIndex (0, 3, 5), true, ((mkRat (182367) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [115, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (164229) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [20, 21, 119], ⟨areaIndex (0, 7, 9), true, ((mkRat (313101) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [128, 26, 87], ⟨areaIndex (1, 2, 3), true, ((mkRat (208427) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [129, 26, 117], ⟨areaIndex (1, 2, 7), true, ((mkRat (246981) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [128, 36, 41], ⟨areaIndex (2, 3, 5), true, ((mkRat (317931) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [40, 127, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (146353) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [10, 20, 101, 130, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (161807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [144, 140, 45, 101, 58], ⟨areaIndex (3, 7, 9), true, ((mkRat (58413) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [41, 1, 33, 10, 87, 14, 124], ⟨areaIndex (1, 3, 5), true, ((mkRat (229331) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [33, 135, 98, 1, 117, 14, 124], ⟨areaIndex (1, 5, 7), true, ((mkRat (61093) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [27, 140, 40, 3, 134, 101, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (78549) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [147, 20, 41, 3, 33, 101, 59], ⟨areaIndex (1, 3, 6), true, ((mkRat (208953) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 9), [147, 140, 132, 101, 149, 104, 53], ⟨areaIndex (3, 5, 9), true, ((mkRat (88209) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [143, 20, 41, 9, 36, 101, 59], ⟨areaIndex (2, 3, 6), true, ((mkRat (133279) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 9), [41, 140, 133, 101, 151, 20, 59], ⟨areaIndex (3, 6, 9), true, ((mkRat (136743) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [138, 26, 41, 136, 145, 25, 60], ⟨areaIndex (0, 5, 6), true, ((mkRat (16433) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [144, 137, 135, 150, 101, 131, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (292037) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 2 3), [136, 144, 141, 135, 54, 62, 50], ⟨areaIndex (2, 4, 7), true, ((mkRat (198871) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 5), [147, 139, 138, 134, 120, 40, 50], ⟨areaIndex (4, 5, 9), true, ((mkRat (72269) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 45, 101, 134, 3, 40, 126], ⟨areaIndex (1, 3, 7), true, ((mkRat (6681) 25000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [141, 45, 35, 134, 142, 40, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (33313) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [27, 154, 10, 33, 1, 41, 50], ⟨areaIndex (4, 5, 6), true, ((mkRat (17047) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [144, 154, 135, 41, 101, 160, 55], ⟨areaIndex (5, 6, 7), true, ((mkRat (72679) 500000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [144, 36, 156, 41, 35, 160, 125], ⟨areaIndex (2, 3, 4), true, ((mkRat (156627) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [5, 45, 162, 140, 6, 146, 55], ⟨areaIndex (2, 7, 9), true, ((mkRat (159163) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [147, 50, 120], ⟨areaIndex (0, 3, 5), false, ((mkRat (8236) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [33, 120, 154], ⟨areaIndex (0, 1, 6), true, ((mkRat (162547) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [155, 165, 20], ⟨areaIndex (0, 1, 7), true, ((mkRat (710131) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [144, 10, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (223429) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [40, 10, 126], ⟨areaIndex (0, 3, 9), true, ((mkRat (202719) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [41, 145, 154], ⟨areaIndex (0, 3, 5), true, ((mkRat (386271) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [160, 14, 154], ⟨areaIndex (0, 4, 6), true, ((mkRat (9021) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [157, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (165269) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [118, 170, 20], ⟨areaIndex (0, 4, 7), true, ((mkRat (104873) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [45, 58, 140], ⟨areaIndex (0, 4, 9), false, ((mkRat (272659) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [154, 20, 161], ⟨areaIndex (0, 5, 7), true, ((mkRat (184911) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [152, 36, 41], ⟨areaIndex (2, 3, 5), true, ((mkRat (319279) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [159, 163, 45], ⟨areaIndex (2, 4, 7), true, ((mkRat (52341) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [40, 146, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (151413) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [50, 147, 169, 120, 172, 109, 177], ⟨areaIndex (4, 5, 7), true, ((mkRat (361471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [122, 33, 154, 120, 168, 149, 153], ⟨areaIndex (3, 5, 9), true, ((mkRat (24679) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [164, 41, 154, 145, 166, 158, 148], ⟨areaIndex (1, 6, 7), true, ((mkRat (83063) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [164, 41, 154, 145, 172, 177, 178], ⟨areaIndex (4, 6, 7), true, ((mkRat (16617) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [164, 41, 154, 145, 140, 146, 47], ⟨areaIndex (6, 7, 9), true, ((mkRat (8611) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [58, 178, 174, 14, 1, 166], ⟨areaIndex (0, 1, 5), true, ((mkRat (26391) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 7, true⟩, [58, 178, 174, 14, 58], ⟨areaIndex (0, 5, 7), false, ((mkRat (124237) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [58, 178, 174, 14, 53, 109], ⟨areaIndex (1, 5, 7), false, ((mkRat (376039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [58, 178, 174, 14, 55, 177], ⟨areaIndex (3, 4, 5), false, ((mkRat (59743) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 8, true⟩, [58, 178, 174, 14, 57, 68, 42], ⟨areaIndex (3, 5, 8), false, ((mkRat (677839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [58, 181, 20, 170, 10, 167], ⟨areaIndex (0, 3, 6), true, ((mkRat (170967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [58, 181, 20, 170, 58], ⟨areaIndex (0, 4, 6), false, ((mkRat (221497) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 7, false⟩, [58, 181, 20, 170, 9, 176], ⟨areaIndex (2, 6, 7), true, ((mkRat (126099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [58, 45, 140, 171, 167, 177], ⟨areaIndex (3, 7, 9), true, ((mkRat (15187) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [184, 161, 20, 154, 5, 175, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (67673) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [187, 48, 43, 179, 27, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (53789) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [147, 169, 183], ⟨areaIndex (0, 1, 3), true, ((mkRat (360583) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [33, 183, 154], ⟨areaIndex (0, 1, 6), true, ((mkRat (82507) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [180, 195, 20], ⟨areaIndex (0, 1, 7), true, ((mkRat (9441) 12500))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [41, 188, 154], ⟨areaIndex (0, 3, 5), true, ((mkRat (395431) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [189, 160, 14], ⟨areaIndex (0, 5, 6), false, ((mkRat (106809) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [181, 170, 20], ⟨areaIndex (0, 4, 7), true, ((mkRat (173853) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [20, 21, 182], ⟨areaIndex (0, 7, 9), true, ((mkRat (5059) 15625))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [192, 26, 150], ⟨areaIndex (1, 2, 3), true, ((mkRat (437299) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [190, 26, 180], ⟨areaIndex (1, 2, 7), true, ((mkRat (551351) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [40, 191, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (38437) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [202, 29, 25, 109, 185], ⟨areaIndex (1, 2, 4), true, ((mkRat (88571) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [147, 14, 29, 197, 186], ⟨areaIndex (0, 1, 5), true, ((mkRat (3799) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [41, 195, 33, 188, 198], ⟨areaIndex (1, 3, 6), true, ((mkRat (218111) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [203, 200, 45, 167, 58], ⟨areaIndex (3, 7, 9), true, ((mkRat (126483) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [41, 1, 33, 10, 206, 14, 189], ⟨areaIndex (1, 3, 5), true, ((mkRat (50101) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [33, 199, 161, 1, 180, 14, 189], ⟨areaIndex (1, 5, 7), true, ((mkRat (70689) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [208, 20, 41, 196, 33, 167, 184], ⟨areaIndex (1, 3, 6), true, ((mkRat (230037) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 5), [10, 25, 14, 201, 197, 204, 186], ⟨areaIndex (0, 1, 2), true, ((mkRat (403301) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [197, 26, 41, 211, 188, 25, 60], ⟨areaIndex (0, 5, 6), true, ((mkRat (142933) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [203, 195, 199, 210, 167, 131, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (20901) 62500))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [194, 45, 167, 193, 196, 40, 173], ⟨areaIndex (1, 3, 7), true, ((mkRat (147937) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [27, 212, 10, 33, 1, 41, 50], ⟨areaIndex (4, 5, 6), true, ((mkRat (69521) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [203, 212, 199, 41, 167, 215, 55], ⟨areaIndex (5, 6, 7), true, ((mkRat (157701) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [208, 197, 205], ⟨areaIndex (0, 1, 3), true, ((mkRat (47969) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [208, 50, 205], ⟨areaIndex (0, 3, 5), false, ((mkRat (7578) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [33, 205, 212], ⟨areaIndex (0, 1, 6), true, ((mkRat (357501) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [213, 219, 20], ⟨areaIndex (0, 1, 7), true, ((mkRat (784917) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [203, 10, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (238219) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [41, 188, 212], ⟨areaIndex (0, 3, 5), true, ((mkRat (4069) 10000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [215, 14, 212], ⟨areaIndex (0, 4, 6), true, ((mkRat (14999) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [181, 223, 20], ⟨areaIndex (0, 4, 7), true, ((mkRat (4417) 5000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [212, 20, 216], ⟨areaIndex (0, 5, 7), true, ((mkRat (196817) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [40, 207, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (312483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [50, 208, 222, 205, 224, 109, 226], ⟨areaIndex (4, 5, 7), true, ((mkRat (79169) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 1, 7, false⟩, [53, 209, 225, 205, 53], ⟨areaIndex (1, 5, 7), false, ((mkRat (341863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [53, 213, 20, 219, 217, 221], ⟨areaIndex (0, 3, 6), true, ((mkRat (22831) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 1, 3, false⟩, [53, 213, 20, 219, 50, 214], ⟨areaIndex (1, 3, 6), false, ((mkRat (283149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [218, 41, 212, 229, 217, 208], ⟨areaIndex (1, 3, 6), true, ((mkRat (241513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [218, 41, 212, 229, 220, 214, 209], ⟨areaIndex (1, 6, 7), true, ((mkRat (191457) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [58, 227, 225, 14, 55, 226], ⟨areaIndex (3, 4, 5), false, ((mkRat (90453) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [231, 229, 219], ⟨areaIndex (0, 1, 3), true, ((mkRat (390831) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [232, 219, 20], ⟨areaIndex (0, 1, 7), true, ((mkRat (166683) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [53, 232, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (381151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [221, 219, 234, 20, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (23023) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [231, 205, 33, 234, 236], ⟨areaIndex (1, 3, 5), true, ((mkRat (133877) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 7⟩), [228, 236, 33, 235, 232], ⟨areaIndex (0, 1, 5), false, ((mkRat (68937) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [41, 234, 238, 237, 230], ⟨areaIndex (0, 3, 5), true, ((mkRat (86181) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [238, 14, 29, 240, 239], ⟨areaIndex (3, 4, 5), true, ((mkRat (94253) 200000))⟩⟩]⟩, .interval 241 233⟩

def bittt_node_rmpppmmmmmppmStage0Input : Box := [((mkRat (694899) 1000000), 1), ((mkRat (175943) 500000), (mkRat (917939) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198447) 500000)), ((mkRat (63537) 500000), (mkRat (374921) 1000000)), ((mkRat (91611) 250000), (mkRat (702629) 1000000)), ((mkRat (154341) 500000), (mkRat (690509) 1000000)), ((mkRat (227959) 1000000), (mkRat (269477) 500000)), ((mkRat (10801) 12500), 1), ((mkRat (109303) 250000), (mkRat (869181) 1000000)), ((mkRat (205743) 500000), (mkRat (87889) 100000)), ((mkRat (613819) 1000000), 1), ((mkRat (377067) 1000000), (mkRat (210927) 250000)), ((mkRat (246621) 500000), (mkRat (108039) 125000))]

def bittt_node_rmpppmmmmmppmStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmpppmmmmmppmStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmmppmStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmmppmStage0Facts1 : List SFact := bittt_node_rmpppmmmmmppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppmStage0Facts0
theorem bittt_node_rmpppmmmmmppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts0 bittt_node_rmpppmmmmmppmStage0SignData1 = some bittt_node_rmpppmmmmmppmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmmppmStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmmppmStage0Facts2 : List SFact := bittt_node_rmpppmmmmmppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppmStage0Facts1
theorem bittt_node_rmpppmmmmmppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts1 bittt_node_rmpppmmmmmppmStage0SignData2 = some bittt_node_rmpppmmmmmppmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmmppmStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmmppmStage0Facts3 : List SFact := bittt_node_rmpppmmmmmppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppmStage0Facts2
theorem bittt_node_rmpppmmmmmppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts2 bittt_node_rmpppmmmmmppmStage0SignData3 = some bittt_node_rmpppmmmmmppmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmmppmStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmmppmStage0Facts4 : List SFact := bittt_node_rmpppmmmmmppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppmStage0Facts3
theorem bittt_node_rmpppmmmmmppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts3 bittt_node_rmpppmmmmmppmStage0SignData4 = some bittt_node_rmpppmmmmmppmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmmppmStage0.signs.drop 32).take 8
def bittt_node_rmpppmmmmmppmStage0Facts5 : List SFact := bittt_node_rmpppmmmmmppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppmStage0Facts4
theorem bittt_node_rmpppmmmmmppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts4 bittt_node_rmpppmmmmmppmStage0SignData5 = some bittt_node_rmpppmmmmmppmStage0Facts5 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0SignData6 : List SignStep := (bittt_node_rmpppmmmmmppmStage0.signs.drop 40).take 1
def bittt_node_rmpppmmmmmppmStage0Facts6 : List SFact := bittt_node_rmpppmmmmmppmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppmStage0Facts5
theorem bittt_node_rmpppmmmmmppmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts5 bittt_node_rmpppmmmmmppmStage0SignData6 = some bittt_node_rmpppmmmmmppmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts0 bittt_node_rmpppmmmmmppmStage0.signs = some bittt_node_rmpppmmmmmppmStage0Facts6 := by
  let chunks := bittt_node_rmpppmmmmmppmStage0SignData1 ++ (bittt_node_rmpppmmmmmppmStage0SignData2 ++ (bittt_node_rmpppmmmmmppmStage0SignData3 ++ (bittt_node_rmpppmmmmmppmStage0SignData4 ++ (bittt_node_rmpppmmmmmppmStage0SignData5 ++ (bittt_node_rmpppmmmmmppmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmmppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts0 steps = some bittt_node_rmpppmmmmmppmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmmppmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmmppmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmmppmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmmppmStage0Signs4_checked (replaySigns_compose bittt_node_rmpppmmmmmppmStage0Signs5_checked (bittt_node_rmpppmmmmmppmStage0Signs6_checked))))))

theorem bittt_node_rmpppmmmmmppmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmmppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmmppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmmppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmmppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmmppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmmppmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmmppmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmmppmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Seeds8_checked :
    (listSlice bittt_node_rmpppmmmmmppmStage0.area.seeds (64,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Seeds_checked : bittt_node_rmpppmmmmmppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmppmStage0Seeds0_checked, bittt_node_rmpppmmmmmppmStage0Seeds1_checked, bittt_node_rmpppmmmmmppmStage0Seeds2_checked, bittt_node_rmpppmmmmmppmStage0Seeds3_checked, bittt_node_rmpppmmmmmppmStage0Seeds4_checked, bittt_node_rmpppmmmmmppmStage0Seeds5_checked, bittt_node_rmpppmmmmmppmStage0Seeds6_checked, bittt_node_rmpppmmmmmppmStage0Seeds7_checked, bittt_node_rmpppmmmmmppmStage0Seeds8_checked]

def bittt_node_rmpppmmmmmppmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (694899) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (16118314173) 125000000000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (19231097729) 125000000000))⟩,
    ⟨34, true, ((mkRat (95266909697) 113375000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (823) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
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
    ⟨247, true, ((mkRat (279) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (917939) 1000000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (198447) 500000))⟩,
    ⟨16, false, ((mkRat (690509) 1000000))⟩,
    ⟨17, false, (1)⟩,
    ⟨23, false, ((mkRat (83761015811) 226750000000))⟩,
    ⟨24, false, ((mkRat (917939) 1000000))⟩,
    ⟨27, false, ((mkRat (797855137959) 1000000000000))⟩,
    ⟨34, false, ((mkRat (990577891) 1000000000))⟩,
    ⟨35, false, ((mkRat (344877375919) 500000000000))⟩,
    ⟨47, false, ((mkRat (239834821) 250000000))⟩,
    ⟨137, false, ((mkRat (191967) 250000))⟩,
    ⟨234, false, ((mkRat (85291469057) 113375000000))⟩,
    ⟨235, false, ((mkRat (247544244564671) 453500000000000))⟩,
    ⟨358, false, ((mkRat (47023577047) 62500000000))⟩,
    ⟨57, false, ((mkRat (29367) 50000))⟩,
    ⟨467, false, ((mkRat (29367) 50000))⟩,
    ⟨46, false, ((mkRat (29367) 50000))⟩,
    ⟨49, false, ((mkRat (29367) 50000))⟩,
    ⟨15, true, ((mkRat (23581) 250000))⟩,
    ⟨36, true, ((mkRat (21701) 200000))⟩,
    ⟨135, true, ((mkRat (21259) 200000))⟩,
    ⟨136, true, ((mkRat (55207) 500000))⟩,
    ⟨37, true, ((mkRat (138367) 1000000))⟩,
    ⟨134, true, ((mkRat (2309) 15625))⟩,
    ⟨379, true, ((mkRat (94553) 1000000))⟩,
    ⟨567, false, ((mkRat (387633) 1000000))⟩,
    ⟨135, true, ((mkRat (165259) 1000000))⟩,
    ⟨345, true, ((mkRat (38021) 200000))⟩,
    ⟨136, true, ((mkRat (31593) 200000))⟩,
    ⟨346, true, ((mkRat (7293) 40000))⟩,
    ⟨157, true, ((mkRat (176859) 1000000))⟩,
    ⟨167, true, ((mkRat (222813) 1000000))⟩,
    ⟨458, true, ((mkRat (9837) 100000))⟩,
    ⟨137, true, ((mkRat (60457) 250000))⟩,
    ⟨456, true, ((mkRat (50269) 500000))⟩,
    ⟨567, true, ((mkRat (1836) 15625))⟩,
    ⟨234, true, ((mkRat (78997) 500000))⟩,
    ⟨16, true, ((mkRat (70081) 250000))⟩,
    ⟨16, false, ((mkRat (684187) 1000000))⟩,
    ⟨37, true, ((mkRat (79971) 500000))⟩,
    ⟨39, true, ((mkRat (345941) 1000000))⟩,
    ⟨35, true, ((mkRat (58901) 200000))⟩,
    ⟨46, true, ((mkRat (143269) 500000))⟩,
    ⟨48, true, ((mkRat (28437) 100000))⟩,
    ⟨57, true, ((mkRat (18969) 62500))⟩,
    ⟨347, true, ((mkRat (280553) 1000000))⟩,
    ⟨458, true, ((mkRat (142169) 1000000))⟩,
    ⟨459, true, ((mkRat (61869) 500000))⟩,
    ⟨345, true, ((mkRat (246669) 1000000))⟩,
    ⟨36, true, ((mkRat (109461) 1000000))⟩,
    ⟨35, false, ((mkRat (650909) 1000000))⟩,
    ⟨167, true, ((mkRat (260029) 1000000))⟩,
    ⟨467, true, ((mkRat (356947) 1000000))⟩,
    ⟨679, true, ((mkRat (119797) 1000000))⟩,
    ⟨359, true, ((mkRat (136297) 1000000))⟩,
    ⟨15, true, ((mkRat (96699) 1000000))⟩,
    ⟨457, false, ((mkRat (140709) 250000))⟩,
    ⟨16, false, ((mkRat (284729) 500000))⟩,
    ⟨36, true, ((mkRat (12923) 100000))⟩,
    ⟨46, false, ((mkRat (509393) 1000000))⟩,
    ⟨379, true, ((mkRat (12137) 125000))⟩,
    ⟨236, true, ((mkRat (122451) 1000000))⟩,
    ⟨149, true, ((mkRat (9977) 100000))⟩,
    ⟨239, true, ((mkRat (16809) 125000))⟩,
    ⟨47, true, ((mkRat (411711) 500000))⟩,
    ⟨569, false, ((mkRat (93) 625))⟩,
    ⟨16, true, ((mkRat (282699) 1000000))⟩,
    ⟨35, true, ((mkRat (31523) 100000))⟩,
    ⟨48, true, ((mkRat (328169) 1000000))⟩,
    ⟨49, true, ((mkRat (154869) 500000))⟩,
    ⟨79, true, ((mkRat (305797) 1000000))⟩,
    ⟨123, true, ((mkRat (46677) 125000))⟩,
    ⟨127, true, ((mkRat (446029) 1000000))⟩,
    ⟨235, true, ((mkRat (308451) 1000000))⟩,
    ⟨347, true, ((mkRat (35387) 125000))⟩,
    ⟨457, true, ((mkRat (154869) 500000))⟩,
    ⟨134, true, ((mkRat (78731) 500000))⟩,
    ⟨379, true, ((mkRat (6609) 62500))⟩,
    ⟨135, true, ((mkRat (199229) 1000000))⟩,
    ⟨157, true, ((mkRat (109629) 500000))⟩,
    ⟨139, true, ((mkRat (134103) 1000000))⟩,
    ⟨136, true, ((mkRat (4169) 25000))⟩,
    ⟨346, true, ((mkRat (196817) 1000000))⟩,
    ⟨137, true, ((mkRat (15443) 62500))⟩,
    ⟨249, true, ((mkRat (11133) 100000))⟩,
    ⟨456, true, ((mkRat (101439) 1000000))⟩,
    ⟨567, true, ((mkRat (120263) 1000000))⟩,
    ⟨234, true, ((mkRat (219377) 1000000))⟩,
    ⟨37, true, ((mkRat (82019) 500000))⟩,
    ⟨46, true, ((mkRat (287439) 1000000))⟩,
    ⟨57, false, ((mkRat (278301) 500000))⟩,
    ⟨49, false, ((mkRat (560543) 1000000))⟩,
    ⟨57, true, ((mkRat (306263) 1000000))⟩,
    ⟨347, true, ((mkRat (9117) 31250))⟩,
    ⟨359, true, ((mkRat (38901) 250000))⟩,
    ⟨458, true, ((mkRat (78919) 500000))⟩,
    ⟨469, true, ((mkRat (65009) 500000))⟩,
    ⟨345, true, ((mkRat (137829) 500000))⟩,
    ⟨459, true, ((mkRat (34799) 250000))⟩,
    ⟨35, false, ((mkRat (3887) 6250))⟩,
    ⟨167, true, ((mkRat (294411) 1000000))⟩,
    ⟨467, true, ((mkRat (93747) 250000))⟩,
    ⟨679, true, ((mkRat (63363) 500000))⟩,
    ⟨15, true, ((mkRat (96967) 1000000))⟩,
    ⟨457, false, ((mkRat (560077) 1000000))⟩,
    ⟨16, false, ((mkRat (550653) 1000000))⟩,
    ⟨36, true, ((mkRat (130607) 1000000))⟩,
    ⟨46, false, ((mkRat (61419) 125000))⟩,
    ⟨379, true, ((mkRat (108897) 1000000))⟩,
    ⟨236, true, ((mkRat (64499) 500000))⟩,
    ⟨149, true, ((mkRat (12621) 125000))⟩,
    ⟨239, true, ((mkRat (468) 3125))⟩,
    ⟨357, true, ((mkRat (82563) 500000))⟩,
    ⟨16, true, ((mkRat (282967) 1000000))⟩,
    ⟨35, true, ((mkRat (316607) 1000000))⟩,
    ⟨48, true, ((mkRat (171919) 500000))⟩,
    ⟨49, true, ((mkRat (81299) 250000))⟩,
    ⟨79, true, ((mkRat (156363) 500000))⟩,
    ⟨123, true, ((mkRat (194379) 500000))⟩,
    ⟨127, true, ((mkRat (480411) 1000000))⟩,
    ⟨235, true, ((mkRat (157499) 500000))⟩,
    ⟨347, true, ((mkRat (294897) 1000000))⟩,
    ⟨457, true, ((mkRat (81299) 250000))⟩,
    ⟨134, true, ((mkRat (33357) 200000))⟩,
    ⟨379, true, ((mkRat (3501) 31250))⟩,
    ⟨135, true, ((mkRat (13013) 62500))⟩,
    ⟨157, true, ((mkRat (117169) 500000))⟩,
    ⟨139, true, ((mkRat (13891) 100000))⟩,
    ⟨136, true, ((mkRat (89077) 500000))⟩,
    ⟨346, true, ((mkRat (42707) 200000))⟩,
    ⟨245, true, ((mkRat (128947) 1000000))⟩,
    ⟨267, true, ((mkRat (47401) 500000))⟩,
    ⟨137, true, ((mkRat (12999) 50000))⟩,
    ⟨249, true, ((mkRat (117497) 1000000))⟩,
    ⟨456, true, ((mkRat (51153) 500000))⟩,
    ⟨567, true, ((mkRat (60967) 500000))⟩,
    ⟨234, true, ((mkRat (117263) 500000))⟩,
    ⟨37, true, ((mkRat (175839) 1000000))⟩,
    ⟨39, true, ((mkRat (186369) 500000))⟩,
    ⟨46, true, ((mkRat (144153) 500000))⟩,
    ⟨57, false, ((mkRat (67643) 125000))⟩,
    ⟨49, false, ((mkRat (276807) 500000))⟩,
    ⟨57, true, ((mkRat (153967) 500000))⟩,
    ⟨347, true, ((mkRat (18627) 62500))⟩,
    ⟨359, true, ((mkRat (81873) 500000))⟩,
    ⟨458, true, ((mkRat (81631) 500000))⟩,
    ⟨469, true, ((mkRat (135407) 1000000))⟩,
    ⟨345, true, ((mkRat (72191) 250000))⟩,
    ⟨459, true, ((mkRat (72451) 500000))⟩,
    ⟨35, false, ((mkRat (304407) 500000))⟩,
    ⟨167, true, ((mkRat (308471) 1000000))⟩,
    ⟨467, true, ((mkRat (76823) 200000))⟩,
    ⟨469, true, ((mkRat (139603) 1000000))⟩,
    ⟨679, true, ((mkRat (129471) 1000000))⟩,
    ⟨15, true, ((mkRat (97129) 1000000))⟩,
    ⟨25, false, ((mkRat (9299) 15625))⟩,
    ⟨345, false, ((mkRat (547697) 1000000))⟩,
    ⟨457, false, ((mkRat (279203) 500000))⟩,
    ⟨16, false, ((mkRat (541139) 1000000))⟩,
    ⟨36, true, ((mkRat (67151) 500000))⟩,
    ⟨46, false, ((mkRat (19289) 40000))⟩,
    ⟨379, true, ((mkRat (57099) 500000))⟩,
    ⟨236, true, ((mkRat (8197) 62500))⟩,
    ⟨26, false, ((mkRat (5691) 12500))⟩,
    ⟨149, true, ((mkRat (2553) 25000))⟩,
    ⟨239, true, ((mkRat (153543) 1000000))⟩,
    ⟨12, true, ((mkRat (12763) 40000))⟩,
    ⟨35, true, ((mkRat (160151) 500000))⟩,
    ⟨48, true, ((mkRat (174631) 500000))⟩,
    ⟨49, true, ((mkRat (165451) 500000))⟩,
    ⟨79, true, ((mkRat (315471) 1000000))⟩,
    ⟨123, true, ((mkRat (201153) 500000))⟩,
    ⟨127, true, ((mkRat (496273) 1000000))⟩,
    ⟨235, true, ((mkRat (9911) 31250))⟩,
    ⟨347, true, ((mkRat (150099) 500000))⟩,
    ⟨457, true, ((mkRat (165451) 500000))⟩,
    ⟨134, true, ((mkRat (170621) 1000000))⟩,
    ⟨25, true, ((mkRat (129263) 1000000))⟩,
    ⟨367, true, ((mkRat (49753) 500000))⟩,
    ⟨379, true, ((mkRat (115763) 1000000))⟩,
    ⟨135, true, ((mkRat (214347) 1000000))⟩,
    ⟨157, true, ((mkRat (15113) 62500))⟩,
    ⟨139, true, ((mkRat (71051) 500000))⟩,
    ⟨136, true, ((mkRat (93163) 500000))⟩,
    ⟨346, true, ((mkRat (224381) 1000000))⟩,
    ⟨245, true, ((mkRat (4053) 31250))⟩,
    ⟨137, true, ((mkRat (33219) 125000))⟩,
    ⟨249, true, ((mkRat (121199) 1000000))⟩,
    ⟨456, true, ((mkRat (51331) 500000))⟩,
    ⟨567, true, ((mkRat (61857) 500000))⟩,
    ⟨234, true, ((mkRat (3747) 15625))⟩,
    ⟨267, true, ((mkRat (24463) 250000))⟩,
    ⟨12, false, ((mkRat (903419) 1000000))⟩,
    ⟨24, true, ((mkRat (351959) 1000000))⟩,
    ⟨37, true, ((mkRat (9057) 50000))⟩,
    ⟨39, true, ((mkRat (379667) 1000000))⟩,
    ⟨46, true, ((mkRat (144331) 500000))⟩,
    ⟨57, false, ((mkRat (267719) 500000))⟩,
    ⟨49, false, ((mkRat (550869) 1000000))⟩,
    ⟨57, true, ((mkRat (154857) 500000))⟩,
    ⟨347, true, ((mkRat (301763) 1000000))⟩,
    ⟨359, true, ((mkRat (167787) 1000000))⟩,
    ⟨458, true, ((mkRat (82997) 500000))⟩,
    ⟨345, true, ((mkRat (147679) 500000))⟩,
    ⟨459, true, ((mkRat (74083) 500000))⟩,
    ⟨35, false, ((mkRat (30111) 50000))⟩,
    ⟨167, true, ((mkRat (315337) 1000000))⟩,
    ⟨467, true, ((mkRat (19441) 50000))⟩,
    ⟨469, true, ((mkRat (142041) 1000000))⟩,
    ⟨679, true, ((mkRat (130871) 1000000))⟩,
    ⟨15, true, ((mkRat (97301) 1000000))⟩,
    ⟨25, false, ((mkRat (147419) 250000))⟩,
    ⟨345, false, ((mkRat (272749) 500000))⟩,
    ⟨457, false, ((mkRat (278313) 500000))⟩,
    ⟨16, false, ((mkRat (107247) 200000))⟩,
    ⟨36, true, ((mkRat (67981) 500000))⟩,
    ⟨46, false, ((mkRat (5969) 12500))⟩,
    ⟨379, true, ((mkRat (14599) 125000))⟩,
    ⟨236, true, ((mkRat (32983) 250000))⟩,
    ⟨26, false, ((mkRat (2823) 6250))⟩,
    ⟨149, true, ((mkRat (51297) 500000))⟩,
    ⟨239, true, ((mkRat (154979) 1000000))⟩,
    ⟨12, true, ((mkRat (79891) 250000))⟩,
    ⟨35, true, ((mkRat (160981) 500000))⟩,
    ⟨48, true, ((mkRat (175997) 500000))⟩,
    ⟨49, true, ((mkRat (167083) 500000))⟩,
    ⟨79, true, ((mkRat (316871) 1000000))⟩,
    ⟨123, true, ((mkRat (205629) 500000))⟩,
    ⟨127, true, ((mkRat (506189) 1000000))⟩,
    ⟨235, true, ((mkRat (79483) 250000))⟩,
    ⟨347, true, ((mkRat (37849) 125000))⟩,
    ⟨457, true, ((mkRat (167083) 500000))⟩,
    ⟨134, true, ((mkRat (86097) 500000))⟩,
    ⟨25, true, ((mkRat (130751) 1000000))⟩,
    ⟨367, true, ((mkRat (102769) 1000000))⟩,
    ⟨379, true, ((mkRat (14699) 125000))⟩,
    ⟨135, true, ((mkRat (4361) 20000))⟩,
    ⟨157, true, ((mkRat (122937) 500000))⟩,
    ⟨139, true, ((mkRat (35881) 250000))⟩,
    ⟨136, true, ((mkRat (1519) 8000))⟩,
    ⟨346, true, ((mkRat (229051) 1000000))⟩,
    ⟨245, true, ((mkRat (32557) 250000))⟩,
    ⟨137, true, ((mkRat (53643) 200000))⟩,
    ⟨249, true, ((mkRat (123541) 1000000))⟩,
    ⟨456, true, ((mkRat (102809) 1000000))⟩,
    ⟨567, true, ((mkRat (62267) 500000))⟩,
    ⟨234, true, ((mkRat (15151) 62500))⟩,
    ⟨267, true, ((mkRat (50207) 500000))⟩,
    ⟨279, true, ((mkRat (128057) 1000000))⟩,
    ⟨12, false, ((mkRat (178983) 200000))⟩,
    ⟨37, true, ((mkRat (91867) 500000))⟩,
    ⟨39, true, ((mkRat (95603) 250000))⟩,
    ⟨46, true, ((mkRat (288809) 1000000))⟩,
    ⟨57, false, ((mkRat (266087) 500000))⟩,
    ⟨49, false, ((mkRat (549469) 1000000))⟩,
    ⟨57, true, ((mkRat (155267) 500000))⟩,
    ⟨247, true, ((mkRat (172299) 500000))⟩,
    ⟨347, true, ((mkRat (37949) 125000))⟩,
    ⟨359, true, ((mkRat (84797) 500000))⟩,
    ⟨458, true, ((mkRat (167571) 1000000))⟩,
    ⟨345, true, ((mkRat (149189) 500000))⟩,
    ⟨459, true, ((mkRat (149913) 1000000))⟩,
    ⟨35, false, ((mkRat (749) 1250))⟩,
    ⟨167, true, ((mkRat (318893) 1000000))⟩,
    ⟨467, true, ((mkRat (39121) 100000))⟩,
    ⟨469, true, ((mkRat (8959) 62500))⟩,
    ⟨679, true, ((mkRat (131563) 1000000))⟩,
    ⟨15, true, ((mkRat (97381) 1000000))⟩,
    ⟨25, false, ((mkRat (586553) 1000000))⟩,
    ⟨345, false, ((mkRat (272237) 500000))⟩,
    ⟨457, false, ((mkRat (277903) 500000))⟩,
    ⟨16, false, ((mkRat (533743) 1000000))⟩,
    ⟨36, true, ((mkRat (136771) 1000000))⟩,
    ⟨46, false, ((mkRat (47513) 100000))⟩,
    ⟨279, true, ((mkRat (25747) 200000))⟩,
    ⟨379, true, ((mkRat (14761) 125000))⟩,
    ⟨236, true, ((mkRat (132307) 1000000))⟩,
    ⟨26, false, ((mkRat (449621) 1000000))⟩,
    ⟨149, true, ((mkRat (102789) 1000000))⟩,
    ⟨239, true, ((mkRat (155637) 1000000))⟩,
    ⟨12, true, ((mkRat (80283) 250000))⟩,
    ⟨16, true, ((mkRat (283381) 1000000))⟩,
    ⟨17, true, ((mkRat (347637) 500000))⟩,
    ⟨35, true, ((mkRat (322771) 1000000))⟩,
    ⟨48, true, ((mkRat (353571) 1000000))⟩,
    ⟨49, true, ((mkRat (335913) 1000000))⟩,
    ⟨79, true, ((mkRat (317563) 1000000))⟩,
    ⟨123, true, ((mkRat (207591) 500000))⟩,
    ⟨127, true, ((mkRat (512307) 1000000))⟩,
    ⟨235, true, ((mkRat (318307) 1000000))⟩,
    ⟨247, true, ((mkRat (86319) 250000))⟩,
    ⟨347, true, ((mkRat (38011) 125000))⟩,
    ⟨457, true, ((mkRat (335913) 1000000))⟩,
    ⟨15, true, ((mkRat (3047) 31250))⟩,
    ⟨134, true, ((mkRat (172931) 1000000))⟩,
    ⟨25, true, ((mkRat (131569) 1000000))⟩,
    ⟨279, true, ((mkRat (16151) 125000))⟩,
    ⟨367, true, ((mkRat (104403) 1000000))⟩,
    ⟨379, true, ((mkRat (118473) 1000000))⟩,
    ⟨135, true, ((mkRat (109921) 500000))⟩,
    ⟨157, true, ((mkRat (247967) 1000000))⟩,
    ⟨139, true, ((mkRat (144331) 1000000))⟩,
    ⟨136, true, ((mkRat (192029) 1000000))⟩,
    ⟨346, true, ((mkRat (46307) 200000))⟩,
    ⟨245, true, ((mkRat (130501) 1000000))⟩,
    ⟨137, true, ((mkRat (269663) 1000000))⟩,
    ⟨249, true, ((mkRat (124781) 1000000))⟩,
    ⟨456, true, ((mkRat (102877) 1000000))⟩,
    ⟨567, true, ((mkRat (124937) 1000000))⟩,
    ⟨234, true, ((mkRat (243717) 1000000))⟩,
    ⟨267, true, ((mkRat (25449) 250000))⟩,
    ⟨12, false, ((mkRat (222591) 250000))⟩,
    ⟨16, true, ((mkRat (17719) 62500))⟩,
    ⟨17, true, ((mkRat (695397) 1000000))⟩,
    ⟨37, true, ((mkRat (18503) 100000))⟩,
    ⟨39, true, ((mkRat (95953) 250000))⟩,
    ⟨46, true, ((mkRat (288877) 1000000))⟩,
    ⟨57, false, ((mkRat (530427) 1000000))⟩,
    ⟨467, false, ((mkRat (577463) 1000000))⟩,
    ⟨49, false, ((mkRat (548777) 1000000))⟩,
    ⟨57, true, ((mkRat (310937) 1000000))⟩,
    ⟨247, true, ((mkRat (346989) 1000000))⟩,
    ⟨347, true, ((mkRat (304473) 1000000))⟩,
    ⟨359, true, ((mkRat (170583) 1000000))⟩,
    ⟨458, true, ((mkRat (8421) 50000))⟩,
    ⟨345, true, ((mkRat (74979) 250000))⟩,
    ⟨459, true, ((mkRat (150817) 1000000))⟩,
    ⟨35, false, ((mkRat (298831) 500000))⟩,
    ⟨167, true, ((mkRat (64193) 200000))⟩,
    ⟨467, true, ((mkRat (392419) 1000000))⟩,
    ⟨469, true, ((mkRat (144029) 1000000))⟩,
    ⟨679, true, ((mkRat (131907) 1000000))⟩,
    ⟨15, true, ((mkRat (19511) 200000))⟩,
    ⟨25, false, ((mkRat (292441) 500000))⟩,
    ⟨345, false, ((mkRat (135993) 250000))⟩,
    ⟨457, false, ((mkRat (555403) 1000000))⟩,
    ⟨567, false, ((mkRat (896) 3125))⟩,
    ⟨16, false, ((mkRat (532483) 1000000))⟩,
    ⟨36, true, ((mkRat (68587) 500000))⟩,
    ⟨46, false, ((mkRat (473921) 1000000))⟩,
    ⟨279, true, ((mkRat (5191) 40000))⟩,
    ⟨379, true, ((mkRat (29681) 250000))⟩,
    ⟨236, true, ((mkRat (132503) 1000000))⟩,
    ⟨26, false, ((mkRat (11213) 25000))⟩,
    ⟨149, true, ((mkRat (643) 6250))⟩,
    ⟨239, true, ((mkRat (155963) 1000000))⟩,
    ⟨16, true, ((mkRat (56711) 200000))⟩,
    ⟨17, true, ((mkRat (8719) 12500))⟩,
    ⟨35, true, ((mkRat (161587) 500000))⟩,
    ⟨48, true, ((mkRat (17721) 50000))⟩,
    ⟨49, true, ((mkRat (336817) 1000000))⟩,
    ⟨79, true, ((mkRat (317907) 1000000))⟩,
    ⟨123, true, ((mkRat (104383) 250000))⟩,
    ⟨127, true, ((mkRat (515761) 1000000))⟩,
    ⟨235, true, ((mkRat (318503) 1000000))⟩,
    ⟨247, true, ((mkRat (86889) 250000))⟩,
    ⟨347, true, ((mkRat (76181) 250000))⟩,
    ⟨457, true, ((mkRat (336817) 1000000))⟩,
    ⟨15, true, ((mkRat (97761) 1000000))⟩,
    ⟨134, true, ((mkRat (173289) 1000000))⟩,
    ⟨25, true, ((mkRat (131983) 1000000))⟩,
    ⟨279, true, ((mkRat (130087) 1000000))⟩,
    ⟨379, true, ((mkRat (59459) 500000))⟩,
    ⟨135, true, ((mkRat (8833) 40000))⟩,
    ⟨157, true, ((mkRat (124543) 500000))⟩,
    ⟨139, true, ((mkRat (72443) 500000))⟩,
    ⟨136, true, ((mkRat (38691) 200000))⟩,
    ⟨346, true, ((mkRat (116421) 500000))⟩,
    ⟨245, true, ((mkRat (65319) 500000))⟩,
    ⟨137, true, ((mkRat (270657) 1000000))⟩,
    ⟨249, true, ((mkRat (25099) 200000))⟩,
    ⟨456, true, ((mkRat (102911) 1000000))⟩,
    ⟨567, true, ((mkRat (62569) 500000))⟩,
    ⟨234, true, ((mkRat (30619) 125000))⟩,
    ⟨12, false, ((mkRat (888003) 1000000))⟩,
    ⟨16, true, ((mkRat (283761) 1000000))⟩,
    ⟨17, true, ((mkRat (348863) 500000))⟩,
    ⟨37, true, ((mkRat (92833) 500000))⟩,
    ⟨39, true, ((mkRat (48063) 125000))⟩,
    ⟨46, true, ((mkRat (288911) 1000000))⟩,
    ⟨57, false, ((mkRat (529523) 1000000))⟩,
    ⟨467, false, ((mkRat (577429) 1000000))⟩,
    ⟨49, false, ((mkRat (548433) 1000000))⟩,
    ⟨57, true, ((mkRat (155569) 500000))⟩,
    ⟨247, true, ((mkRat (174291) 500000))⟩,
    ⟨347, true, ((mkRat (152459) 500000))⟩,
    ⟨359, true, ((mkRat (107) 625))⟩,
    ⟨458, true, ((mkRat (168911) 1000000))⟩,
    ⟨345, true, ((mkRat (60143) 200000))⟩,
    ⟨459, true, ((mkRat (37823) 250000))⟩,
    ⟨35, false, ((mkRat (596863) 1000000))⟩,
    ⟨167, true, ((mkRat (322351) 1000000))⟩,
    ⟨467, true, ((mkRat (393039) 1000000))⟩,
    ⟨469, true, ((mkRat (144387) 1000000))⟩,
    ⟨679, true, ((mkRat (66041) 500000))⟩,
    ⟨15, true, ((mkRat (97801) 1000000))⟩,
    ⟨25, false, ((mkRat (584017) 1000000))⟩,
    ⟨345, false, ((mkRat (543721) 1000000))⟩,
    ⟨457, false, ((mkRat (277601) 500000))⟩,
    ⟨567, false, ((mkRat (28607) 100000))⟩,
    ⟨16, false, ((mkRat (531837) 1000000))⟩,
    ⟨36, true, ((mkRat (34343) 250000))⟩,
    ⟨46, false, ((mkRat (473301) 1000000))⟩,
    ⟨279, true, ((mkRat (130427) 1000000))⟩,
    ⟨379, true, ((mkRat (59521) 500000))⟩,
    ⟨236, true, ((mkRat (26521) 200000))⟩,
    ⟨26, false, ((mkRat (447949) 1000000))⟩,
    ⟨149, true, ((mkRat (25731) 250000))⟩,
    ⟨239, true, ((mkRat (78113) 500000))⟩,
    ⟨16, true, ((mkRat (283801) 1000000))⟩,
    ⟨17, true, ((mkRat (43697) 62500))⟩,
    ⟨35, true, ((mkRat (80843) 250000))⟩,
    ⟨48, true, ((mkRat (354911) 1000000))⟩,
    ⟨49, true, ((mkRat (84323) 250000))⟩,
    ⟨79, true, ((mkRat (159041) 500000))⟩,
    ⟨235, true, ((mkRat (63721) 200000))⟩,
    ⟨247, true, ((mkRat (174461) 500000))⟩,
    ⟨347, true, ((mkRat (152521) 500000))⟩,
    ⟨457, true, ((mkRat (84323) 250000))⟩,
    ⟨15, true, ((mkRat (97939) 1000000))⟩,
    ⟨134, true, ((mkRat (34693) 200000))⟩,
    ⟨25, true, ((mkRat (13219) 100000))⟩,
    ⟨379, true, ((mkRat (5957) 50000))⟩,
    ⟨135, true, ((mkRat (44279) 200000))⟩,
    ⟨157, true, ((mkRat (62431) 250000))⟩,
    ⟨139, true, ((mkRat (145211) 1000000))⟩,
    ⟨136, true, ((mkRat (194283) 1000000))⟩,
    ⟨346, true, ((mkRat (46703) 200000))⟩,
    ⟨245, true, ((mkRat (65353) 500000))⟩,
    ⟨137, true, ((mkRat (135619) 500000))⟩,
    ⟨456, true, ((mkRat (102927) 1000000))⟩,
    ⟨567, true, ((mkRat (125237) 1000000))⟩,
    ⟨234, true, ((mkRat (246061) 1000000))⟩,
    ⟨12, false, ((mkRat (443393) 500000))⟩,
    ⟨16, true, ((mkRat (283939) 1000000))⟩,
    ⟨17, true, ((mkRat (69929) 100000))⟩,
    ⟨37, true, ((mkRat (2906) 15625))⟩,
    ⟨39, true, ((mkRat (24053) 62500))⟩,
    ⟨46, true, ((mkRat (288927) 1000000))⟩,
    ⟨57, false, ((mkRat (66131) 125000))⟩,
    ⟨49, false, ((mkRat (274129) 500000))⟩,
    ⟨57, true, ((mkRat (311237) 1000000))⟩,
    ⟨347, true, ((mkRat (15257) 50000))⟩,
    ⟨359, true, ((mkRat (171559) 1000000))⟩,
    ⟨458, true, ((mkRat (84601) 500000))⟩,
    ⟨345, true, ((mkRat (150563) 500000))⟩,
    ⟨459, true, ((mkRat (75771) 500000))⟩,
    ⟨35, false, ((mkRat (149113) 250000))⟩,
    ⟨167, true, ((mkRat (12927) 40000))⟩,
    ⟨467, true, ((mkRat (98339) 250000))⟩,
    ⟨469, true, ((mkRat (144573) 1000000))⟩,
    ⟨679, true, ((mkRat (132171) 1000000))⟩,
    ⟨15, true, ((mkRat (48981) 500000))⟩,
    ⟨25, false, ((mkRat (291781) 500000))⟩,
    ⟨345, false, ((mkRat (271799) 500000))⟩,
    ⟨457, false, ((mkRat (555103) 1000000))⟩,
    ⟨16, false, ((mkRat (265753) 500000))⟩,
    ⟨36, true, ((mkRat (137471) 1000000))⟩,
    ⟨46, false, ((mkRat (59123) 125000))⟩,
    ⟨379, true, ((mkRat (59601) 500000))⟩,
    ⟨236, true, ((mkRat (66329) 500000))⟩,
    ⟨26, false, ((mkRat (447649) 1000000))⟩,
    ⟨149, true, ((mkRat (51473) 500000))⟩,
    ⟨239, true, ((mkRat (3911) 25000))⟩,
    ⟨16, true, ((mkRat (141981) 500000))⟩,
    ⟨17, true, ((mkRat (700137) 1000000))⟩,
    ⟨35, true, ((mkRat (323471) 1000000))⟩,
    ⟨48, true, ((mkRat (177601) 500000))⟩,
    ⟨49, true, ((mkRat (168771) 500000))⟩,
    ⟨79, true, ((mkRat (318171) 1000000))⟩,
    ⟨235, true, ((mkRat (159329) 500000))⟩,
    ⟨347, true, ((mkRat (152601) 500000))⟩,
    ⟨457, true, ((mkRat (168771) 500000))⟩,
    ⟨15, true, ((mkRat (24511) 250000))⟩,
    ⟨134, true, ((mkRat (86777) 500000))⟩,
    ⟨25, true, ((mkRat (66147) 500000))⟩,
    ⟨379, true, ((mkRat (119251) 1000000))⟩,
    ⟨135, true, ((mkRat (110853) 500000))⟩,
    ⟨157, true, ((mkRat (250073) 1000000))⟩,
    ⟨139, true, ((mkRat (14539) 100000))⟩,
    ⟨136, true, ((mkRat (97371) 500000))⟩,
    ⟨346, true, ((mkRat (29233) 125000))⟩,
    ⟨245, true, ((mkRat (130741) 1000000))⟩,
    ⟨137, true, ((mkRat (271559) 1000000))⟩,
    ⟨456, true, ((mkRat (20587) 200000))⟩,
    ⟨567, true, ((mkRat (62643) 500000))⟩,
    ⟨12, false, ((mkRat (177231) 200000))⟩,
    ⟨16, true, ((mkRat (71011) 250000))⟩,
    ⟨17, true, ((mkRat (700219) 1000000))⟩,
    ⟨37, true, ((mkRat (5817) 31250))⟩,
    ⟨39, true, ((mkRat (385023) 1000000))⟩,
    ⟨46, true, ((mkRat (57787) 200000))⟩,
    ⟨57, false, ((mkRat (264399) 500000))⟩,
    ⟨49, false, ((mkRat (548169) 1000000))⟩,
    ⟨57, true, ((mkRat (155643) 500000))⟩,
    ⟨347, true, ((mkRat (305251) 1000000))⟩,
    ⟨359, true, ((mkRat (171761) 1000000))⟩,
    ⟨458, true, ((mkRat (169367) 1000000))⟩,
    ⟨345, true, ((mkRat (301339) 1000000))⟩,
    ⟨459, true, ((mkRat (151673) 1000000))⟩,
    ⟨35, false, ((mkRat (596239) 1000000))⟩,
    ⟨167, true, ((mkRat (323637) 1000000))⟩,
    ⟨467, true, ((mkRat (393519) 1000000))⟩,
    ⟨679, true, ((mkRat (16527) 125000))⟩,
    ⟨15, true, ((mkRat (98057) 1000000))⟩,
    ⟨345, false, ((mkRat (33971) 62500))⟩,
    ⟨16, false, ((mkRat (66417) 125000))⟩,
    ⟨36, true, ((mkRat (137521) 1000000))⟩,
    ⟨46, false, ((mkRat (472821) 1000000))⟩,
    ⟨379, true, ((mkRat (119283) 1000000))⟩,
    ⟨236, true, ((mkRat (66343) 500000))⟩,
    ⟨149, true, ((mkRat (102957) 1000000))⟩,
    ⟨16, true, ((mkRat (284057) 1000000))⟩,
    ⟨17, true, ((mkRat (350347) 500000))⟩,
    ⟨35, true, ((mkRat (323521) 1000000))⟩,
    ⟨48, true, ((mkRat (355367) 1000000))⟩,
    ⟨49, true, ((mkRat (337673) 1000000))⟩,
    ⟨79, true, ((mkRat (39777) 125000))⟩,
    ⟨235, true, ((mkRat (159343) 500000))⟩,
    ⟨347, true, ((mkRat (305283) 1000000))⟩,
    ⟨457, true, ((mkRat (337673) 1000000))⟩,
    ⟨15, true, ((mkRat (98103) 1000000))⟩,
    ⟨134, true, ((mkRat (173599) 1000000))⟩,
    ⟨25, true, ((mkRat (66173) 500000))⟩,
    ⟨379, true, ((mkRat (29827) 250000))⟩,
    ⟨135, true, ((mkRat (13867) 62500))⟩,
    ⟨157, true, ((mkRat (250259) 1000000))⟩,
    ⟨136, true, ((mkRat (194989) 1000000))⟩,
    ⟨346, true, ((mkRat (117023) 500000))⟩,
    ⟨245, true, ((mkRat (130759) 1000000))⟩,
    ⟨137, true, ((mkRat (271731) 1000000))⟩,
    ⟨456, true, ((mkRat (102939) 1000000))⟩,
    ⟨567, true, ((mkRat (125311) 1000000))⟩,
    ⟨16, true, ((mkRat (284103) 1000000))⟩,
    ⟨17, true, ((mkRat (35037) 50000))⟩,
    ⟨24, true, ((mkRat (71221) 200000))⟩,
    ⟨37, true, ((mkRat (7449) 40000))⟩,
    ⟨46, true, ((mkRat (288939) 1000000))⟩,
    ⟨57, true, ((mkRat (311311) 1000000))⟩,
    ⟨123, true, ((mkRat (16827) 40000))⟩,
    ⟨347, true, ((mkRat (76327) 250000))⟩,
    ⟨345, true, ((mkRat (301449) 1000000))⟩,
    ⟨35, false, ((mkRat (596129) 1000000))⟩,
    ⟨167, true, ((mkRat (161943) 500000))⟩,
    ⟨467, true, ((mkRat (393603) 1000000))⟩,
    ⟨46, false, ((mkRat (472737) 1000000))⟩,
    ⟨379, true, ((mkRat (29831) 250000))⟩]
theorem bittt_node_rmpppmmmmmppmStage0Records_eq : bittt_node_rmpppmmmmmppmStage0Records = bittt_node_rmpppmmmmmppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmmppmStage0Area0_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area1_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area2_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area3_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area4_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area5_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area6_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area7_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area8_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area9_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area10_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area11_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area12_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area13_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area14_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area15_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area16_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area17_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area18_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area19_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area20_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area21_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area22_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area23_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area24_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area25_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area26_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area27_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area28_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area29_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area30_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area31_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area32_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area33_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area34_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area35_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area36_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area37_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area38_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area39_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area40_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area41_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area42_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area43_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area44_checked :
    bittt_node_rmpppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records (528,5) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Area_checked :
    bittt_node_rmpppmmmmmppmStage0.area.check .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmmppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 5)] bittt_node_rmpppmmmmmppmStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmmppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmppmStage0Area0_checked, bittt_node_rmpppmmmmmppmStage0Area1_checked, bittt_node_rmpppmmmmmppmStage0Area2_checked, bittt_node_rmpppmmmmmppmStage0Area3_checked, bittt_node_rmpppmmmmmppmStage0Area4_checked, bittt_node_rmpppmmmmmppmStage0Area5_checked, bittt_node_rmpppmmmmmppmStage0Area6_checked, bittt_node_rmpppmmmmmppmStage0Area7_checked, bittt_node_rmpppmmmmmppmStage0Area8_checked, bittt_node_rmpppmmmmmppmStage0Area9_checked, bittt_node_rmpppmmmmmppmStage0Area10_checked, bittt_node_rmpppmmmmmppmStage0Area11_checked, bittt_node_rmpppmmmmmppmStage0Area12_checked, bittt_node_rmpppmmmmmppmStage0Area13_checked, bittt_node_rmpppmmmmmppmStage0Area14_checked, bittt_node_rmpppmmmmmppmStage0Area15_checked, bittt_node_rmpppmmmmmppmStage0Area16_checked, bittt_node_rmpppmmmmmppmStage0Area17_checked, bittt_node_rmpppmmmmmppmStage0Area18_checked, bittt_node_rmpppmmmmmppmStage0Area19_checked, bittt_node_rmpppmmmmmppmStage0Area20_checked, bittt_node_rmpppmmmmmppmStage0Area21_checked, bittt_node_rmpppmmmmmppmStage0Area22_checked, bittt_node_rmpppmmmmmppmStage0Area23_checked, bittt_node_rmpppmmmmmppmStage0Area24_checked, bittt_node_rmpppmmmmmppmStage0Area25_checked, bittt_node_rmpppmmmmmppmStage0Area26_checked, bittt_node_rmpppmmmmmppmStage0Area27_checked, bittt_node_rmpppmmmmmppmStage0Area28_checked, bittt_node_rmpppmmmmmppmStage0Area29_checked, bittt_node_rmpppmmmmmppmStage0Area30_checked, bittt_node_rmpppmmmmmppmStage0Area31_checked, bittt_node_rmpppmmmmmppmStage0Area32_checked, bittt_node_rmpppmmmmmppmStage0Area33_checked, bittt_node_rmpppmmmmmppmStage0Area34_checked, bittt_node_rmpppmmmmmppmStage0Area35_checked, bittt_node_rmpppmmmmmppmStage0Area36_checked, bittt_node_rmpppmmmmmppmStage0Area37_checked, bittt_node_rmpppmmmmmppmStage0Area38_checked, bittt_node_rmpppmmmmmppmStage0Area39_checked, bittt_node_rmpppmmmmmppmStage0Area40_checked, bittt_node_rmpppmmmmmppmStage0Area41_checked, bittt_node_rmpppmmmmmppmStage0Area42_checked, bittt_node_rmpppmmmmmppmStage0Area43_checked, bittt_node_rmpppmmmmmppmStage0Area44_checked]

theorem bittt_node_rmpppmmmmmppmStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmmppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmmppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmmppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmmmmppmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Factors4_checked :
    (listSlice bittt_node_rmpppmmmmmppmStage0.coordinate.factors (32,1)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Factors_checked : bittt_node_rmpppmmmmmppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmppmStage0Factors0_checked, bittt_node_rmpppmmmmmppmStage0Factors1_checked, bittt_node_rmpppmmmmmppmStage0Factors2_checked, bittt_node_rmpppmmmmmppmStage0Factors3_checked, bittt_node_rmpppmmmmmppmStage0Factors4_checked]

def bittt_node_rmpppmmmmmppmStage0CutData1 : List Cut := (bittt_node_rmpppmmmmmppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmmppmStage0CutBox1 : Box := [((mkRat (694899) 1000000), 1), ((mkRat (71221) 200000), (mkRat (917939) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198447) 500000)), ((mkRat (63537) 500000), (mkRat (374921) 1000000)), ((mkRat (91611) 250000), (mkRat (702629) 1000000)), ((mkRat (154341) 500000), (mkRat (690509) 1000000)), ((mkRat (227959) 1000000), (mkRat (269477) 500000)), ((mkRat (436953) 500000), 1), ((mkRat (109303) 250000), (mkRat (743647) 1000000)), ((mkRat (205743) 500000), (mkRat (69989) 100000)), ((mkRat (91961) 125000), 1), ((mkRat (377067) 1000000), (mkRat (210927) 250000)), ((mkRat (246621) 500000), (mkRat (108039) 125000))]
theorem bittt_node_rmpppmmmmmppmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0CutData1 = some bittt_node_rmpppmmmmmppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0CutData2 : List Cut := (bittt_node_rmpppmmmmmppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmmppmStage0CutBox2 : Box := [((mkRat (35037) 50000), 1), ((mkRat (71221) 200000), (mkRat (876161) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (197117) 500000)), ((mkRat (63537) 500000), (mkRat (374921) 1000000)), ((mkRat (91611) 250000), (mkRat (702629) 1000000)), ((mkRat (154341) 500000), (mkRat (690509) 1000000)), ((mkRat (227959) 1000000), (mkRat (269477) 500000)), ((mkRat (436953) 500000), 1), ((mkRat (109303) 250000), (mkRat (743647) 1000000)), ((mkRat (2729) 6250), (mkRat (69989) 100000)), ((mkRat (436953) 500000), 1), ((mkRat (377067) 1000000), (mkRat (210927) 250000)), ((mkRat (246621) 500000), (mkRat (108039) 125000))]
theorem bittt_node_rmpppmmmmmppmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0CutBox1 bittt_node_rmpppmmmmmppmStage0CutData2 = some bittt_node_rmpppmmmmmppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0CutData3 : List Cut := (bittt_node_rmpppmmmmmppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmmppmStage0CutBox3 : Box := [((mkRat (35037) 50000), (mkRat (866083) 1000000)), ((mkRat (203203) 500000), (mkRat (876161) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (194719) 500000)), ((mkRat (63537) 500000), (mkRat (374921) 1000000)), ((mkRat (91611) 250000), (mkRat (317163) 500000)), ((mkRat (154341) 500000), (mkRat (690509) 1000000)), ((mkRat (227959) 1000000), (mkRat (269477) 500000)), ((mkRat (436953) 500000), 1), ((mkRat (218963) 500000), (mkRat (743647) 1000000)), ((mkRat (2729) 6250), (mkRat (69989) 100000)), ((mkRat (436953) 500000), 1), ((mkRat (377067) 1000000), (mkRat (210927) 250000)), ((mkRat (246621) 500000), (mkRat (108039) 125000))]
theorem bittt_node_rmpppmmmmmppmStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0CutBox2 bittt_node_rmpppmmmmmppmStage0CutData3 = some bittt_node_rmpppmmmmmppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0CutData4 : List Cut := (bittt_node_rmpppmmmmmppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmmppmStage0CutBox4 : Box := [((mkRat (35037) 50000), (mkRat (866083) 1000000)), ((mkRat (203203) 500000), (mkRat (876161) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (194719) 500000)), ((mkRat (63537) 500000), (mkRat (374921) 1000000)), ((mkRat (91611) 250000), (mkRat (317163) 500000)), ((mkRat (10251) 31250), (mkRat (690509) 1000000)), ((mkRat (227959) 1000000), (mkRat (65691) 125000)), ((mkRat (436953) 500000), 1), ((mkRat (218963) 500000), (mkRat (743647) 1000000)), ((mkRat (2729) 6250), (mkRat (69989) 100000)), ((mkRat (436953) 500000), 1), ((mkRat (377067) 1000000), (mkRat (798761) 1000000)), ((mkRat (246621) 500000), (mkRat (21169) 25000))]
theorem bittt_node_rmpppmmmmmppmStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0CutBox3 bittt_node_rmpppmmmmmppmStage0CutData4 = some bittt_node_rmpppmmmmmppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0CutData5 : List Cut := (bittt_node_rmpppmmmmmppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmmppmStage0CutBox5 : Box := [((mkRat (35037) 50000), (mkRat (866083) 1000000)), ((mkRat (203203) 500000), (mkRat (876161) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (194719) 500000)), ((mkRat (63537) 500000), (mkRat (374921) 1000000)), ((mkRat (4587) 12500), (mkRat (317163) 500000)), ((mkRat (10251) 31250), (mkRat (338699) 500000)), ((mkRat (236653) 1000000), (mkRat (100407) 200000)), ((mkRat (436953) 500000), 1), ((mkRat (218963) 500000), (mkRat (743647) 1000000)), ((mkRat (2729) 6250), (mkRat (69989) 100000)), ((mkRat (436953) 500000), 1), ((mkRat (47943) 125000), (mkRat (798761) 1000000)), ((mkRat (246621) 500000), (mkRat (21169) 25000))]
theorem bittt_node_rmpppmmmmmppmStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0CutBox4 bittt_node_rmpppmmmmmppmStage0CutData5 = some bittt_node_rmpppmmmmmppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0CutData6 : List Cut := (bittt_node_rmpppmmmmmppmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmmppmStage0CutBox6 : Box := [((mkRat (35037) 50000), (mkRat (866083) 1000000)), ((mkRat (203203) 500000), (mkRat (866083) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (194719) 500000)), ((mkRat (63537) 500000), (mkRat (374921) 1000000)), ((mkRat (4587) 12500), (mkRat (146323) 250000)), ((mkRat (10251) 31250), (mkRat (338699) 500000)), ((mkRat (236653) 1000000), (mkRat (49961) 100000)), ((mkRat (436953) 500000), 1), ((mkRat (218963) 500000), (mkRat (743647) 1000000)), ((mkRat (449727) 1000000), (mkRat (69989) 100000)), ((mkRat (436953) 500000), 1), ((mkRat (47943) 125000), (mkRat (798761) 1000000)), ((mkRat (123587) 250000), (mkRat (21169) 25000))]
theorem bittt_node_rmpppmmmmmppmStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0CutBox5 bittt_node_rmpppmmmmmppmStage0CutData6 = some bittt_node_rmpppmmmmmppmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0CutData7 : List Cut := (bittt_node_rmpppmmmmmppmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmmppmStage0CutBox7 : Box := [((mkRat (35037) 50000), (mkRat (866083) 1000000)), ((mkRat (203203) 500000), (mkRat (866083) 1000000)), ((mkRat (5369) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (92853) 250000)), ((mkRat (63537) 500000), (mkRat (40539) 125000)), ((mkRat (4587) 12500), (mkRat (146323) 250000)), ((mkRat (10251) 31250), (mkRat (338699) 500000)), ((mkRat (236653) 1000000), (mkRat (49961) 100000)), ((mkRat (890947) 1000000), 1), ((mkRat (218963) 500000), (mkRat (743647) 1000000)), ((mkRat (449727) 1000000), (mkRat (69989) 100000)), ((mkRat (436953) 500000), 1), ((mkRat (47943) 125000), (mkRat (798761) 1000000)), ((mkRat (123587) 250000), (mkRat (21169) 25000))]
theorem bittt_node_rmpppmmmmmppmStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0CutBox6 bittt_node_rmpppmmmmmppmStage0CutData7 = some bittt_node_rmpppmmmmmppmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0CutData8 : List Cut := (bittt_node_rmpppmmmmmppmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmmppmStage0CutBox8 : Box := [((mkRat (35037) 50000), (mkRat (866083) 1000000)), ((mkRat (203203) 500000), (mkRat (858141) 1000000)), ((mkRat (5369) 50000), (mkRat (91249) 226750)), ((mkRat (5369) 50000), (mkRat (92853) 250000)), ((mkRat (63537) 500000), (mkRat (40539) 125000)), ((mkRat (4587) 12500), (mkRat (146323) 250000)), ((mkRat (10251) 31250), (mkRat (338699) 500000)), ((mkRat (236653) 1000000), (mkRat (49961) 100000)), ((mkRat (890947) 1000000), 1), ((mkRat (218963) 500000), (mkRat (680413) 1000000)), ((mkRat (449727) 1000000), (mkRat (698749) 1000000)), ((mkRat (890947) 1000000), 1), ((mkRat (47943) 125000), (mkRat (798761) 1000000)), ((mkRat (123587) 250000), (mkRat (21169) 25000))]
theorem bittt_node_rmpppmmmmmppmStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0CutBox7 bittt_node_rmpppmmmmmppmStage0CutData8 = some bittt_node_rmpppmmmmmppmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0CutData9 : List Cut := (bittt_node_rmpppmmmmmppmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmmppmStage0CutBox9 : Box := [((mkRat (35037) 50000), (mkRat (43127) 50000)), ((mkRat (204413) 500000), (mkRat (858141) 1000000)), ((mkRat (5369) 50000), (mkRat (169189) 500000)), ((mkRat (5369) 50000), (mkRat (92853) 250000)), ((mkRat (63537) 500000), (mkRat (40539) 125000)), ((mkRat (377803) 1000000), (mkRat (146323) 250000)), ((mkRat (10251) 31250), (mkRat (338699) 500000)), ((mkRat (236653) 1000000), (mkRat (49961) 100000)), ((mkRat (890947) 1000000), 1), ((mkRat (89883) 200000), (mkRat (680413) 1000000)), ((mkRat (449727) 1000000), (mkRat (698749) 1000000)), ((mkRat (890947) 1000000), 1), ((mkRat (47943) 125000), (mkRat (798761) 1000000)), ((mkRat (123587) 250000), (mkRat (21169) 25000))]
theorem bittt_node_rmpppmmmmmppmStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0CutBox8 bittt_node_rmpppmmmmmppmStage0CutData9 = some bittt_node_rmpppmmmmmppmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0CutData10 : List Cut := (bittt_node_rmpppmmmmmppmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmmppmStage0CutBox10 : Box := [((mkRat (35037) 50000), (mkRat (43127) 50000)), ((mkRat (204413) 500000), (mkRat (858141) 1000000)), ((mkRat (5369) 50000), (mkRat (169189) 500000)), ((mkRat (5369) 50000), (mkRat (92853) 250000)), ((mkRat (63537) 500000), (mkRat (40539) 125000)), ((mkRat (377803) 1000000), (mkRat (146323) 250000)), ((mkRat (329379) 1000000), (mkRat (338699) 500000)), ((mkRat (236653) 1000000), (mkRat (445803) 1000000)), ((mkRat (890947) 1000000), 1), ((mkRat (89883) 200000), (mkRat (680413) 1000000)), ((mkRat (449727) 1000000), (mkRat (698749) 1000000)), ((mkRat (890947) 1000000), 1), ((mkRat (47943) 125000), (mkRat (39421) 50000)), ((mkRat (123587) 250000), (mkRat (421369) 500000))]
theorem bittt_node_rmpppmmmmmppmStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0CutBox9 bittt_node_rmpppmmmmmppmStage0CutData10 = some bittt_node_rmpppmmmmmppmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0CutData11 : List Cut := (bittt_node_rmpppmmmmmppmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmmppmStage0CutBox11 : Box := [((mkRat (35037) 50000), (mkRat (43127) 50000)), ((mkRat (204413) 500000), (mkRat (858141) 1000000)), ((mkRat (5369) 50000), (mkRat (169189) 500000)), ((mkRat (5369) 50000), (mkRat (92853) 250000)), ((mkRat (2087) 15625), (mkRat (40539) 125000)), ((mkRat (377803) 1000000), (mkRat (570657) 1000000)), ((mkRat (329379) 1000000), (mkRat (319157) 500000)), ((mkRat (241027) 1000000), (mkRat (445803) 1000000)), ((mkRat (890947) 1000000), 1), ((mkRat (89883) 200000), (mkRat (680413) 1000000)), ((mkRat (449727) 1000000), (mkRat (698749) 1000000)), ((mkRat (890947) 1000000), 1), ((mkRat (97689) 250000), (mkRat (39421) 50000)), ((mkRat (123587) 250000), (mkRat (421369) 500000))]
theorem bittt_node_rmpppmmmmmppmStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0CutBox10 bittt_node_rmpppmmmmmppmStage0CutData11 = some bittt_node_rmpppmmmmmppmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0CutData12 : List Cut := (bittt_node_rmpppmmmmmppmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmmppmStage0CutBox12 : Box := [((mkRat (35037) 50000), (mkRat (43127) 50000)), ((mkRat (204413) 500000), (mkRat (858141) 1000000)), ((mkRat (108373) 1000000), (mkRat (169189) 500000)), ((mkRat (5369) 50000), (mkRat (362743) 1000000)), ((mkRat (2087) 15625), (mkRat (156779) 500000)), ((mkRat (377803) 1000000), (mkRat (570657) 1000000)), ((mkRat (329379) 1000000), (mkRat (319157) 500000)), ((mkRat (241027) 1000000), (mkRat (445803) 1000000)), ((mkRat (890947) 1000000), 1), ((mkRat (89883) 200000), (mkRat (680413) 1000000)), ((mkRat (9041) 20000), (mkRat (698749) 1000000)), ((mkRat (890947) 1000000), 1), ((mkRat (97689) 250000), (mkRat (39421) 50000)), ((mkRat (126599) 250000), (mkRat (421369) 500000))]
theorem bittt_node_rmpppmmmmmppmStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0CutBox11 bittt_node_rmpppmmmmmppmStage0CutData12 = some bittt_node_rmpppmmmmmppmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0CutData13 : List Cut := (bittt_node_rmpppmmmmmppmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmmppmStage0CutBox13 : Box := [((mkRat (35037) 50000), (mkRat (43127) 50000)), ((mkRat (204413) 500000), (mkRat (858141) 1000000)), ((mkRat (108373) 1000000), (mkRat (169189) 500000)), ((mkRat (107821) 1000000), (mkRat (362743) 1000000)), ((mkRat (2087) 15625), (mkRat (156779) 500000)), ((mkRat (377803) 1000000), (mkRat (570657) 1000000)), ((mkRat (329379) 1000000), (mkRat (319157) 500000)), ((mkRat (241027) 1000000), (mkRat (445803) 1000000)), ((mkRat (448579) 500000), 1), ((mkRat (89883) 200000), (mkRat (676917) 1000000)), ((mkRat (9041) 20000), (mkRat (340443) 500000)), ((mkRat (448579) 500000), 1), ((mkRat (97689) 250000), (mkRat (39421) 50000)), ((mkRat (126599) 250000), (mkRat (421369) 500000))]
theorem bittt_node_rmpppmmmmmppmStage0Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0CutBox12 bittt_node_rmpppmmmmmppmStage0CutData13 = some bittt_node_rmpppmmmmmppmStage0CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0CutData14 : List Cut := (bittt_node_rmpppmmmmmppmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmmmppmStage0CutBox14 : Box := [((mkRat (35037) 50000), (mkRat (171413) 200000)), ((mkRat (204413) 500000), (mkRat (421497) 500000)), ((mkRat (108373) 1000000), (mkRat (334713) 1000000)), ((mkRat (107821) 1000000), (mkRat (362743) 1000000)), ((mkRat (2087) 15625), (mkRat (156779) 500000)), ((mkRat (377803) 1000000), (mkRat (570657) 1000000)), ((mkRat (329379) 1000000), (mkRat (319157) 500000)), ((mkRat (241027) 1000000), (mkRat (445803) 1000000)), ((mkRat (448579) 500000), 1), ((mkRat (450577) 1000000), (mkRat (676917) 1000000)), ((mkRat (9041) 20000), (mkRat (340443) 500000)), ((mkRat (448579) 500000), 1), ((mkRat (97689) 250000), (mkRat (39421) 50000)), ((mkRat (126599) 250000), (mkRat (421369) 500000))]
theorem bittt_node_rmpppmmmmmppmStage0Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0CutBox13 bittt_node_rmpppmmmmmppmStage0CutData14 = some bittt_node_rmpppmmmmmppmStage0CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0CutData15 : List Cut := (bittt_node_rmpppmmmmmppmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmpppmmmmmppmStage0CutBox15 : Box := [((mkRat (35037) 50000), (mkRat (171413) 200000)), ((mkRat (108227) 250000), (mkRat (421497) 500000)), ((mkRat (108373) 1000000), (mkRat (334713) 1000000)), ((mkRat (107821) 1000000), (mkRat (362743) 1000000)), ((mkRat (2087) 15625), (mkRat (156779) 500000)), ((mkRat (192643) 500000), (mkRat (570657) 1000000)), ((mkRat (331483) 1000000), (mkRat (319157) 500000)), ((mkRat (241027) 1000000), (mkRat (445803) 1000000)), ((mkRat (448579) 500000), 1), ((mkRat (450577) 1000000), (mkRat (676917) 1000000)), ((mkRat (9041) 20000), (mkRat (340443) 500000)), ((mkRat (448579) 500000), 1), ((mkRat (97689) 250000), (mkRat (777861) 1000000)), ((mkRat (126599) 250000), (mkRat (167543) 200000))]
theorem bittt_node_rmpppmmmmmppmStage0Cut15_checked : fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0CutBox14 bittt_node_rmpppmmmmmppmStage0CutData15 = some bittt_node_rmpppmmmmmppmStage0CutBox15 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0CutData16 : List Cut := (bittt_node_rmpppmmmmmppmStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmpppmmmmmppmStage0CutBox16 : Box := [((mkRat (35037) 50000), (mkRat (171413) 200000)), ((mkRat (108227) 250000), (mkRat (421497) 500000)), ((mkRat (108373) 1000000), (mkRat (334713) 1000000)), ((mkRat (107821) 1000000), (mkRat (362743) 1000000)), ((mkRat (134541) 1000000), (mkRat (156779) 500000)), ((mkRat (192643) 500000), (mkRat (570657) 1000000)), ((mkRat (331483) 1000000), (mkRat (15709) 25000)), ((mkRat (121179) 500000), (mkRat (85803) 200000)), ((mkRat (448579) 500000), 1), ((mkRat (450577) 1000000), (mkRat (676917) 1000000)), ((mkRat (9041) 20000), (mkRat (340443) 500000)), ((mkRat (448579) 500000), 1), ((mkRat (392273) 1000000), (mkRat (777861) 1000000)), ((mkRat (126599) 250000), (mkRat (167543) 200000))]
theorem bittt_node_rmpppmmmmmppmStage0Cut16_checked : fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0CutBox15 bittt_node_rmpppmmmmmppmStage0CutData16 = some bittt_node_rmpppmmmmmppmStage0CutBox16 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmStage0CutData17 : List Cut := (bittt_node_rmpppmmmmmppmStage0.coordinate.updates.drop 80).take 5
def bittt_node_rmpppmmmmmppmStage0CutBox17 : Box := [((mkRat (35037) 50000), (mkRat (171413) 200000)), ((mkRat (108227) 250000), (mkRat (421497) 500000)), ((mkRat (108373) 1000000), (mkRat (334713) 1000000)), ((mkRat (107821) 1000000), (mkRat (352117) 1000000)), ((mkRat (134541) 1000000), (mkRat (309839) 1000000)), ((mkRat (192643) 500000), (mkRat (141229) 250000)), ((mkRat (331483) 1000000), (mkRat (15709) 25000)), ((mkRat (121179) 500000), (mkRat (85803) 200000)), ((mkRat (448579) 500000), 1), ((mkRat (450577) 1000000), (mkRat (676917) 1000000)), ((mkRat (226661) 500000), (mkRat (340443) 500000)), ((mkRat (448579) 500000), 1), ((mkRat (392273) 1000000), (mkRat (777861) 1000000)), ((mkRat (256093) 500000), (mkRat (167543) 200000))]
theorem bittt_node_rmpppmmmmmppmStage0Cut17_checked : fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0CutBox16 bittt_node_rmpppmmmmmppmStage0CutData17 = some bittt_node_rmpppmmmmmppmStage0CutBox17 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0.coordinate.updates = some bittt_node_rmpppmmmmmppmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmmppmStage0CutData1 ++ (bittt_node_rmpppmmmmmppmStage0CutData2 ++ (bittt_node_rmpppmmmmmppmStage0CutData3 ++ (bittt_node_rmpppmmmmmppmStage0CutData4 ++ (bittt_node_rmpppmmmmmppmStage0CutData5 ++ (bittt_node_rmpppmmmmmppmStage0CutData6 ++ (bittt_node_rmpppmmmmmppmStage0CutData7 ++ (bittt_node_rmpppmmmmmppmStage0CutData8 ++ (bittt_node_rmpppmmmmmppmStage0CutData9 ++ (bittt_node_rmpppmmmmmppmStage0CutData10 ++ (bittt_node_rmpppmmmmmppmStage0CutData11 ++ (bittt_node_rmpppmmmmmppmStage0CutData12 ++ (bittt_node_rmpppmmmmmppmStage0CutData13 ++ (bittt_node_rmpppmmmmmppmStage0CutData14 ++ (bittt_node_rmpppmmmmmppmStage0CutData15 ++ (bittt_node_rmpppmmmmmppmStage0CutData16 ++ (bittt_node_rmpppmmmmmppmStage0CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmmppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmmppmStage0CutBox17 = bittt_node_rmpppmmmmmppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0Input updates = some bittt_node_rmpppmmmmmppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmmppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppmStage0Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppmStage0Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppmStage0Cut14_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppmStage0Cut15_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppmStage0Cut16_checked (bittt_node_rmpppmmmmmppmStage0Cut17_checked))))))))))))))))))

theorem bittt_node_rmpppmmmmmppmStage0Coordinate_checked :
    bittt_node_rmpppmmmmmppmStage0.coordinate.check .bittt bittt_node_rmpppmmmmmppmStage0Input bittt_node_rmpppmmmmmppmStage0Facts6 bittt_node_rmpppmmmmmppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmmppmStage0Factors_checked bittt_node_rmpppmmmmmppmStage0Cuts_checked

theorem bittt_node_rmpppmmmmmppmStage0_checked : bittt_node_rmpppmmmmmppmStage0.check .bittt bittt_node_rmpppmmmmmppmStage0Input (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmmppmStage0Signs_checked bittt_node_rmpppmmmmmppmStage0Area_checked (bittt_node_rmpppmmmmmppmStage0Records_eq ▸ bittt_node_rmpppmmmmmppmStage0Coordinate_checked)

def bittt_node_rmpppmmmmmppmEndInput : Box := [((mkRat (35037) 50000), (mkRat (171413) 200000)), ((mkRat (108227) 250000), (mkRat (421497) 500000)), ((mkRat (108373) 1000000), (mkRat (334713) 1000000)), ((mkRat (107821) 1000000), (mkRat (352117) 1000000)), ((mkRat (134541) 1000000), (mkRat (309839) 1000000)), ((mkRat (192643) 500000), (mkRat (141229) 250000)), ((mkRat (331483) 1000000), (mkRat (15709) 25000)), ((mkRat (121179) 500000), (mkRat (85803) 200000)), ((mkRat (448579) 500000), 1), ((mkRat (450577) 1000000), (mkRat (676917) 1000000)), ((mkRat (226661) 500000), (mkRat (340443) 500000)), ((mkRat (448579) 500000), 1), ((mkRat (392273) 1000000), (mkRat (777861) 1000000)), ((mkRat (256093) 500000), (mkRat (167543) 200000))]

def bittt_node_rmpppmmmmmppmEndFacts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmpppmmmmmppmEndSignData1 : List SignStep := (bittt_node_rmpppmmmmmppmEnd.signs.drop 0).take 8
def bittt_node_rmpppmmmmmppmEndFacts1 : List SFact := bittt_node_rmpppmmmmmppmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppmEndFacts0
theorem bittt_node_rmpppmmmmmppmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts0 bittt_node_rmpppmmmmmppmEndSignData1 = some bittt_node_rmpppmmmmmppmEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmEndSignData2 : List SignStep := (bittt_node_rmpppmmmmmppmEnd.signs.drop 8).take 8
def bittt_node_rmpppmmmmmppmEndFacts2 : List SFact := bittt_node_rmpppmmmmmppmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppmEndFacts1
theorem bittt_node_rmpppmmmmmppmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts1 bittt_node_rmpppmmmmmppmEndSignData2 = some bittt_node_rmpppmmmmmppmEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmEndSignData3 : List SignStep := (bittt_node_rmpppmmmmmppmEnd.signs.drop 16).take 8
def bittt_node_rmpppmmmmmppmEndFacts3 : List SFact := bittt_node_rmpppmmmmmppmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppmEndFacts2
theorem bittt_node_rmpppmmmmmppmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts2 bittt_node_rmpppmmmmmppmEndSignData3 = some bittt_node_rmpppmmmmmppmEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmEndSignData4 : List SignStep := (bittt_node_rmpppmmmmmppmEnd.signs.drop 24).take 8
def bittt_node_rmpppmmmmmppmEndFacts4 : List SFact := bittt_node_rmpppmmmmmppmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppmEndFacts3
theorem bittt_node_rmpppmmmmmppmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts3 bittt_node_rmpppmmmmmppmEndSignData4 = some bittt_node_rmpppmmmmmppmEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmEndSignData5 : List SignStep := (bittt_node_rmpppmmmmmppmEnd.signs.drop 32).take 8
def bittt_node_rmpppmmmmmppmEndFacts5 : List SFact := bittt_node_rmpppmmmmmppmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppmEndFacts4
theorem bittt_node_rmpppmmmmmppmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts4 bittt_node_rmpppmmmmmppmEndSignData5 = some bittt_node_rmpppmmmmmppmEndFacts5 := by
  decide +kernel

def bittt_node_rmpppmmmmmppmEndSignData6 : List SignStep := (bittt_node_rmpppmmmmmppmEnd.signs.drop 40).take 1
def bittt_node_rmpppmmmmmppmEndFacts6 : List SFact := bittt_node_rmpppmmmmmppmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppmEndFacts5
theorem bittt_node_rmpppmmmmmppmEndSigns6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts5 bittt_node_rmpppmmmmmppmEndSignData6 = some bittt_node_rmpppmmmmmppmEndFacts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts0 bittt_node_rmpppmmmmmppmEnd.signs = some bittt_node_rmpppmmmmmppmEndFacts6 := by
  let chunks := bittt_node_rmpppmmmmmppmEndSignData1 ++ (bittt_node_rmpppmmmmmppmEndSignData2 ++ (bittt_node_rmpppmmmmmppmEndSignData3 ++ (bittt_node_rmpppmmmmmppmEndSignData4 ++ (bittt_node_rmpppmmmmmppmEndSignData5 ++ (bittt_node_rmpppmmmmmppmEndSignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmmppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts0 steps = some bittt_node_rmpppmmmmmppmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmmppmEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmmmmppmEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmmmmppmEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmmmmppmEndSigns4_checked (replaySigns_compose bittt_node_rmpppmmmmmppmEndSigns5_checked (bittt_node_rmpppmmmmmppmEndSigns6_checked))))))

theorem bittt_node_rmpppmmmmmppmEndSeeds0_checked :
    (listSlice bittt_node_rmpppmmmmmppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndSeeds1_checked :
    (listSlice bittt_node_rmpppmmmmmppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndSeeds2_checked :
    (listSlice bittt_node_rmpppmmmmmppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndSeeds3_checked :
    (listSlice bittt_node_rmpppmmmmmppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndSeeds4_checked :
    (listSlice bittt_node_rmpppmmmmmppmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndSeeds5_checked :
    (listSlice bittt_node_rmpppmmmmmppmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndSeeds6_checked :
    (listSlice bittt_node_rmpppmmmmmppmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndSeeds7_checked :
    (listSlice bittt_node_rmpppmmmmmppmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndSeeds8_checked :
    (listSlice bittt_node_rmpppmmmmmppmEnd.area.seeds (64,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndSeeds_checked : bittt_node_rmpppmmmmmppmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmppmEndSeeds0_checked, bittt_node_rmpppmmmmmppmEndSeeds1_checked, bittt_node_rmpppmmmmmppmEndSeeds2_checked, bittt_node_rmpppmmmmmppmEndSeeds3_checked, bittt_node_rmpppmmmmmppmEndSeeds4_checked, bittt_node_rmpppmmmmmppmEndSeeds5_checked, bittt_node_rmpppmmmmmppmEndSeeds6_checked, bittt_node_rmpppmmmmmppmEndSeeds7_checked, bittt_node_rmpppmmmmmppmEndSeeds8_checked]

def bittt_node_rmpppmmmmmppmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (35037) 50000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (4713913017) 50000000000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (7941521457) 25000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (108227) 250000))⟩,
    ⟨25, true, ((mkRat (20849173961) 125000000000))⟩,
    ⟨26, true, ((mkRat (13114839633) 125000000000))⟩,
    ⟨27, true, ((mkRat (48764596979) 250000000000))⟩,
    ⟨34, true, ((mkRat (882141862579) 1000000000000))⟩,
    ⟨35, true, ((mkRat (281578858793) 1000000000000))⟩,
    ⟨37, true, ((mkRat (14483) 125000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (823) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (30857462069) 200000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (12453469687) 62500000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (73829508119) 500000000000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (832192419) 4000000000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (72250065261) 100000000000))⟩,
    ⟨13, false, ((mkRat (171413) 200000))⟩,
    ⟨14, false, ((mkRat (60357431321) 200000000000))⟩,
    ⟨16, false, ((mkRat (2692726817) 5000000000))⟩,
    ⟨17, false, ((mkRat (171413) 200000))⟩,
    ⟨23, false, ((mkRat (141080525361) 500000000000))⟩,
    ⟨34, false, ((mkRat (988315114767) 1000000000000))⟩,
    ⟨35, false, ((mkRat (550335388207) 1000000000000))⟩,
    ⟨38, false, ((mkRat (475436067447) 500000000000))⟩,
    ⟨47, false, ((mkRat (951418337283) 1000000000000))⟩,
    ⟨57, false, ((mkRat (504294919843) 1000000000000))⟩,
    ⟨123, false, ((mkRat (2464588439) 3906250000))⟩,
    ⟨137, false, ((mkRat (17767) 31250))⟩,
    ⟨147, false, ((mkRat (387346645071) 1000000000000))⟩,
    ⟨234, false, ((mkRat (675902845031) 1000000000000))⟩,
    ⟨235, false, ((mkRat (420226657943) 1000000000000))⟩,
    ⟨247, false, ((mkRat (787148916779) 1000000000000))⟩,
    ⟨259, false, ((mkRat (568386871857) 1000000000000))⟩,
    ⟨347, false, ((mkRat (15851344293) 31250000000))⟩,
    ⟨348, false, ((mkRat (102192045351) 200000000000))⟩,
    ⟨358, false, ((mkRat (683299796711) 1000000000000))⟩,
    ⟨12, true, ((mkRat (354071) 1000000))⟩,
    ⟨16, true, ((mkRat (140139) 500000))⟩,
    ⟨46, false, ((mkRat (579419) 1000000))⟩,
    ⟨49, false, ((mkRat (579419) 1000000))⟩,
    ⟨15, true, ((mkRat (95109) 1000000))⟩,
    ⟨36, true, ((mkRat (24041) 200000))⟩,
    ⟨135, true, ((mkRat (137433) 1000000))⟩,
    ⟨136, true, ((mkRat (74217) 500000))⟩,
    ⟨37, true, ((mkRat (31953) 200000))⟩,
    ⟨357, true, ((mkRat (8987) 62500))⟩,
    ⟨49, true, ((mkRat (312627) 1000000))⟩,
    ⟨137, true, ((mkRat (57077) 250000))⟩,
    ⟨37, true, ((mkRat (41593) 250000))⟩,
    ⟨379, true, ((mkRat (49039) 500000))⟩,
    ⟨135, true, ((mkRat (9017) 50000))⟩,
    ⟨138, true, ((mkRat (1141) 3125))⟩,
    ⟨139, true, ((mkRat (142531) 1000000))⟩,
    ⟨136, true, ((mkRat (191923) 1000000))⟩,
    ⟨236, true, ((mkRat (23621) 200000))⟩,
    ⟨56, true, ((mkRat (111413) 1000000))⟩,
    ⟨679, true, ((mkRat (25679) 250000))⟩,
    ⟨146, true, ((mkRat (104379) 1000000))⟩,
    ⟨157, true, ((mkRat (192679) 1000000))⟩,
    ⟨167, true, ((mkRat (256513) 1000000))⟩,
    ⟨267, true, ((mkRat (107523) 1000000))⟩,
    ⟨137, true, ((mkRat (250567) 1000000))⟩,
    ⟨456, true, ((mkRat (65857) 500000))⟩,
    ⟨568, true, ((mkRat (78619) 500000))⟩,
    ⟨567, true, ((mkRat (32767) 250000))⟩,
    ⟨16, true, ((mkRat (149761) 500000))⟩,
    ⟨16, false, ((mkRat (15861) 31250))⟩,
    ⟨37, true, ((mkRat (209723) 1000000))⟩,
    ⟨39, true, ((mkRat (197861) 500000))⟩,
    ⟨46, true, ((mkRat (336127) 1000000))⟩,
    ⟨57, true, ((mkRat (335481) 1000000))⟩,
    ⟨79, true, ((mkRat (72179) 250000))⟩,
    ⟨235, true, ((mkRat (60821) 200000))⟩,
    ⟨257, true, ((mkRat (331591) 1000000))⟩,
    ⟨347, true, ((mkRat (142039) 500000))⟩,
    ⟨147, true, ((mkRat (164913) 1000000))⟩,
    ⟨239, true, ((mkRat (135141) 1000000))⟩,
    ⟨359, true, ((mkRat (42597) 250000))⟩,
    ⟨467, true, ((mkRat (353923) 1000000))⟩,
    ⟨469, true, ((mkRat (142181) 1000000))⟩,
    ⟨457, true, ((mkRat (160457) 500000))⟩,
    ⟨459, true, ((mkRat (71229) 500000))⟩,
    ⟨36, true, ((mkRat (149329) 1000000))⟩,
    ⟨167, true, ((mkRat (57823) 200000))⟩,
    ⟨467, true, ((mkRat (48143) 125000))⟩,
    ⟨679, true, ((mkRat (127101) 1000000))⟩,
    ⟨15, true, ((mkRat (10063) 100000))⟩,
    ⟨25, true, ((mkRat (34343) 200000))⟩,
    ⟨16, false, ((mkRat (455839) 1000000))⟩,
    ⟨36, true, ((mkRat (160321) 1000000))⟩,
    ⟨46, false, ((mkRat (18931) 40000))⟩,
    ⟨567, false, ((mkRat (24547) 100000))⟩,
    ⟨49, false, ((mkRat (569703) 1000000))⟩,
    ⟨379, true, ((mkRat (53353) 500000))⟩,
    ⟨236, true, ((mkRat (131931) 1000000))⟩,
    ⟨267, true, ((mkRat (111847) 1000000))⟩,
    ⟨46, true, ((mkRat (342869) 1000000))⟩,
    ⟨146, true, ((mkRat (65039) 500000))⟩,
    ⟨159, true, ((mkRat (15911) 125000))⟩,
    ⟨569, true, ((mkRat (55869) 500000))⟩,
    ⟨149, true, ((mkRat (107461) 1000000))⟩,
    ⟨47, true, ((mkRat (411711) 500000))⟩,
    ⟨12, true, ((mkRat (73069) 200000))⟩,
    ⟨16, true, ((mkRat (305043) 1000000))⟩,
    ⟨35, true, ((mkRat (182367) 500000))⟩,
    ⟨49, true, ((mkRat (164229) 500000))⟩,
    ⟨79, true, ((mkRat (313101) 1000000))⟩,
    ⟨123, true, ((mkRat (208427) 500000))⟩,
    ⟨127, true, ((mkRat (246981) 500000))⟩,
    ⟨235, true, ((mkRat (317931) 1000000))⟩,
    ⟨347, true, ((mkRat (146353) 500000))⟩,
    ⟨36, true, ((mkRat (161807) 1000000))⟩,
    ⟨379, true, ((mkRat (58413) 500000))⟩,
    ⟨135, true, ((mkRat (229331) 1000000))⟩,
    ⟨157, true, ((mkRat (61093) 250000))⟩,
    ⟨139, true, ((mkRat (78549) 500000))⟩,
    ⟨136, true, ((mkRat (208953) 1000000))⟩,
    ⟨359, true, ((mkRat (88209) 500000))⟩,
    ⟨236, true, ((mkRat (133279) 1000000))⟩,
    ⟨369, true, ((mkRat (136743) 1000000))⟩,
    ⟨56, true, ((mkRat (16433) 125000))⟩,
    ⟨167, true, ((mkRat (292037) 1000000))⟩,
    ⟨247, true, ((mkRat (198871) 500000))⟩,
    ⟨459, true, ((mkRat (72269) 500000))⟩,
    ⟨137, true, ((mkRat (6681) 25000))⟩,
    ⟨249, true, ((mkRat (33313) 200000))⟩,
    ⟨456, true, ((mkRat (17047) 125000))⟩,
    ⟨567, true, ((mkRat (72679) 500000))⟩,
    ⟨234, true, ((mkRat (156627) 500000))⟩,
    ⟨279, true, ((mkRat (159163) 1000000))⟩,
    ⟨35, false, ((mkRat (8236) 15625))⟩,
    ⟨16, true, ((mkRat (162547) 500000))⟩,
    ⟨17, true, ((mkRat (710131) 1000000))⟩,
    ⟨37, true, ((mkRat (223429) 1000000))⟩,
    ⟨39, true, ((mkRat (202719) 500000))⟩,
    ⟨35, true, ((mkRat (386271) 1000000))⟩,
    ⟨46, true, ((mkRat (9021) 25000))⟩,
    ⟨49, true, ((mkRat (165269) 500000))⟩,
    ⟨47, true, ((mkRat (104873) 125000))⟩,
    ⟨49, false, ((mkRat (272659) 500000))⟩,
    ⟨57, true, ((mkRat (184911) 500000))⟩,
    ⟨235, true, ((mkRat (319279) 1000000))⟩,
    ⟨247, true, ((mkRat (52341) 125000))⟩,
    ⟨347, true, ((mkRat (151413) 500000))⟩,
    ⟨457, true, ((mkRat (361471) 1000000))⟩,
    ⟨359, true, ((mkRat (24679) 125000))⟩,
    ⟨167, true, ((mkRat (83063) 250000))⟩,
    ⟨467, true, ((mkRat (16617) 40000))⟩,
    ⟨679, true, ((mkRat (8611) 62500))⟩,
    ⟨15, true, ((mkRat (26391) 250000))⟩,
    ⟨57, false, ((mkRat (124237) 250000))⟩,
    ⟨157, false, ((mkRat (376039) 1000000))⟩,
    ⟨345, false, ((mkRat (59743) 125000))⟩,
    ⟨358, false, ((mkRat (677839) 1000000))⟩,
    ⟨36, true, ((mkRat (170967) 1000000))⟩,
    ⟨46, false, ((mkRat (221497) 500000))⟩,
    ⟨267, true, ((mkRat (126099) 1000000))⟩,
    ⟨379, true, ((mkRat (15187) 125000))⟩,
    ⟨236, true, ((mkRat (67673) 500000))⟩,
    ⟨149, true, ((mkRat (53789) 500000))⟩,
    ⟨13, true, ((mkRat (360583) 500000))⟩,
    ⟨16, true, ((mkRat (82507) 250000))⟩,
    ⟨17, true, ((mkRat (9441) 12500))⟩,
    ⟨35, true, ((mkRat (395431) 1000000))⟩,
    ⟨56, false, ((mkRat (106809) 500000))⟩,
    ⟨47, true, ((mkRat (173853) 200000))⟩,
    ⟨79, true, ((mkRat (5059) 15625))⟩,
    ⟨123, true, ((mkRat (437299) 1000000))⟩,
    ⟨127, true, ((mkRat (551351) 1000000))⟩,
    ⟨347, true, ((mkRat (38437) 125000))⟩,
    ⟨124, true, ((mkRat (88571) 500000))⟩,
    ⟨15, true, ((mkRat (3799) 31250))⟩,
    ⟨136, true, ((mkRat (218111) 1000000))⟩,
    ⟨379, true, ((mkRat (126483) 1000000))⟩,
    ⟨135, true, ((mkRat (50101) 200000))⟩,
    ⟨157, true, ((mkRat (70689) 250000))⟩,
    ⟨136, true, ((mkRat (230037) 1000000))⟩,
    ⟨12, true, ((mkRat (403301) 1000000))⟩,
    ⟨56, true, ((mkRat (142933) 1000000))⟩,
    ⟨167, true, ((mkRat (20901) 62500))⟩,
    ⟨137, true, ((mkRat (147937) 500000))⟩,
    ⟨456, true, ((mkRat (69521) 500000))⟩,
    ⟨567, true, ((mkRat (157701) 1000000))⟩,
    ⟨13, true, ((mkRat (47969) 62500))⟩,
    ⟨35, false, ((mkRat (7578) 15625))⟩,
    ⟨16, true, ((mkRat (357501) 1000000))⟩,
    ⟨17, true, ((mkRat (784917) 1000000))⟩,
    ⟨37, true, ((mkRat (238219) 1000000))⟩,
    ⟨35, true, ((mkRat (4069) 10000))⟩,
    ⟨46, true, ((mkRat (14999) 40000))⟩,
    ⟨47, true, ((mkRat (4417) 5000))⟩,
    ⟨57, true, ((mkRat (196817) 500000))⟩,
    ⟨347, true, ((mkRat (312483) 1000000))⟩,
    ⟨457, true, ((mkRat (79169) 200000))⟩,
    ⟨157, false, ((mkRat (341863) 1000000))⟩,
    ⟨36, true, ((mkRat (22831) 125000))⟩,
    ⟨136, false, ((mkRat (283149) 1000000))⟩,
    ⟨136, true, ((mkRat (241513) 1000000))⟩,
    ⟨167, true, ((mkRat (191457) 500000))⟩,
    ⟨345, false, ((mkRat (90453) 200000))⟩,
    ⟨13, true, ((mkRat (390831) 500000))⟩,
    ⟨17, true, ((mkRat (166683) 200000))⟩,
    ⟨16, false, ((mkRat (381151) 1000000))⟩,
    ⟨36, true, ((mkRat (23023) 125000))⟩,
    ⟨135, true, ((mkRat (133877) 500000))⟩,
    ⟨15, false, ((mkRat (68937) 500000))⟩,
    ⟨35, true, ((mkRat (86181) 200000))⟩,
    ⟨345, true, ((mkRat (94253) 200000))⟩]
theorem bittt_node_rmpppmmmmmppmEndRecords_eq : bittt_node_rmpppmmmmmppmEndRecords = bittt_node_rmpppmmmmmppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmmppmEndArea0_checked :
    bittt_node_rmpppmmmmmppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 bittt_node_rmpppmmmmmppmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndArea1_checked :
    bittt_node_rmpppmmmmmppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 bittt_node_rmpppmmmmmppmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndArea2_checked :
    bittt_node_rmpppmmmmmppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 bittt_node_rmpppmmmmmppmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndArea3_checked :
    bittt_node_rmpppmmmmmppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 bittt_node_rmpppmmmmmppmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndArea4_checked :
    bittt_node_rmpppmmmmmppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 bittt_node_rmpppmmmmmppmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndArea5_checked :
    bittt_node_rmpppmmmmmppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 bittt_node_rmpppmmmmmppmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndArea6_checked :
    bittt_node_rmpppmmmmmppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 bittt_node_rmpppmmmmmppmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndArea7_checked :
    bittt_node_rmpppmmmmmppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 bittt_node_rmpppmmmmmppmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndArea8_checked :
    bittt_node_rmpppmmmmmppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 bittt_node_rmpppmmmmmppmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndArea9_checked :
    bittt_node_rmpppmmmmmppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 bittt_node_rmpppmmmmmppmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndArea10_checked :
    bittt_node_rmpppmmmmmppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 bittt_node_rmpppmmmmmppmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndArea11_checked :
    bittt_node_rmpppmmmmmppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 bittt_node_rmpppmmmmmppmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndArea12_checked :
    bittt_node_rmpppmmmmmppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 bittt_node_rmpppmmmmmppmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndArea13_checked :
    bittt_node_rmpppmmmmmppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 bittt_node_rmpppmmmmmppmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndArea14_checked :
    bittt_node_rmpppmmmmmppmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 bittt_node_rmpppmmmmmppmEndRecords (168,4) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppmEndArea_checked :
    bittt_node_rmpppmmmmmppmEnd.area.check .bittt bittt_node_rmpppmmmmmppmEndInput bittt_node_rmpppmmmmmppmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmmppmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 4)] bittt_node_rmpppmmmmmppmEndRecords_eq (by decide +kernel) bittt_node_rmpppmmmmmppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmppmEndArea0_checked, bittt_node_rmpppmmmmmppmEndArea1_checked, bittt_node_rmpppmmmmmppmEndArea2_checked, bittt_node_rmpppmmmmmppmEndArea3_checked, bittt_node_rmpppmmmmmppmEndArea4_checked, bittt_node_rmpppmmmmmppmEndArea5_checked, bittt_node_rmpppmmmmmppmEndArea6_checked, bittt_node_rmpppmmmmmppmEndArea7_checked, bittt_node_rmpppmmmmmppmEndArea8_checked, bittt_node_rmpppmmmmmppmEndArea9_checked, bittt_node_rmpppmmmmmppmEndArea10_checked, bittt_node_rmpppmmmmmppmEndArea11_checked, bittt_node_rmpppmmmmmppmEndArea12_checked, bittt_node_rmpppmmmmmppmEndArea13_checked, bittt_node_rmpppmmmmmppmEndArea14_checked]

theorem bittt_node_rmpppmmmmmppmEnd_checked : bittt_node_rmpppmmmmmppmEnd.check .bittt bittt_node_rmpppmmmmmppmEndInput (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmpppmmmmmppmEndSigns_checked bittt_node_rmpppmmmmmppmEndArea_checked
  rw [← bittt_node_rmpppmmmmmppmEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmmmmmppm : Branch :=
  .refine bittt_node_rmpppmmmmmppmStage0 (.area bittt_node_rmpppmmmmmppmEnd)

theorem bittt_node_rmpppmmmmmppm_checked : bittt_node_rmpppmmmmmppm.check .bittt [((mkRat (694899) 1000000), 1), ((mkRat (175943) 500000), (mkRat (917939) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198447) 500000)), ((mkRat (63537) 500000), (mkRat (374921) 1000000)), ((mkRat (91611) 250000), (mkRat (702629) 1000000)), ((mkRat (154341) 500000), (mkRat (690509) 1000000)), ((mkRat (227959) 1000000), (mkRat (269477) 500000)), ((mkRat (10801) 12500), 1), ((mkRat (109303) 250000), (mkRat (869181) 1000000)), ((mkRat (205743) 500000), (mkRat (87889) 100000)), ((mkRat (613819) 1000000), 1), ((mkRat (377067) 1000000), (mkRat (210927) 250000)), ((mkRat (246621) 500000), (mkRat (108039) 125000))] (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  change bittt_node_rmpppmmmmmppmStage0.check .bittt bittt_node_rmpppmmmmmppmStage0Input (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) && (bittt_node_rmpppmmmmmppmEnd.check .bittt bittt_node_rmpppmmmmmppmEndInput (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true
  rw [bittt_node_rmpppmmmmmppmStage0_checked, bittt_node_rmpppmmmmmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
