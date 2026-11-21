module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpppppmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmpppppmpStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-26492652543) 62500000000)),
    .box (0, 3, 6) true ((mkRat (-2545550687) 20000000000)),
    .box (0, 3, 9) true ((mkRat (-79823277137) 200000000000)),
    .box (0, 4, 6) false ((mkRat (-146314681) 3125000000)),
    .box (0, 4, 9) false ((mkRat (-2576580417) 12500000000)),
    .box (0, 5, 7) false ((mkRat (-60635991693) 250000000000)),
    .box (0, 5, 8) false ((mkRat (-19033781787) 200000000000)),
    .box (0, 5, 9) false ((mkRat (-25064547597) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-170025728377) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-125460893) 50000000000)),
    .box (1, 5, 6) true ((mkRat (2119922313) 31250000000)),
    .box (1, 5, 7) true ((mkRat (5008487247) 250000000000)),
    .box (1, 5, 8) true ((mkRat (-11636144367) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (580783203) 50000000000)),
    .box (1, 6, 7) true ((mkRat (24086589847) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-11120345103) 250000000000)),
    .box (1, 6, 9) true ((mkRat (8770971213) 100000000000)),
    .box (2, 4, 5) true ((mkRat (-2542291423) 20000000000)),
    .box (2, 4, 9) false ((mkRat (69415367543) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-64745826053) 200000000000)),
    .box (2, 5, 8) false ((mkRat (-61567764149) 250000000000)),
    .box (2, 5, 9) false ((mkRat (-177470504211) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-36987246289) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-230901111489) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (-20766504759) 250000000000)),
    .box (3, 6, 8) false ((mkRat (19620278083) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-21454978561) 125000000000)),
    .box (4, 5, 9) true ((mkRat (-10072672509) 125000000000)),
    .box (4, 6, 7) true ((mkRat (-673648701) 125000000000)),
    .box (4, 6, 9) true ((mkRat (8463820113) 100000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (61439516673) 250000000000)),
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (10509409) 15625000)),
    .plucker ⟨7, 0, 3, 5, 9⟩ ((0, 7, 9), true),
    .plucker ⟨7, 0, 5, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true),
    .capacity ⟨(0, 7, 8), [6], 9, ((0, 8, 9), true)⟩ true ((mkRat (6832243281) 10000000000)),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 6, 9), true),
    .plucker ⟨8, 0, 1, 2, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (11270363267) 12500000000))),
    (.floor (0, 3, 5) true, ((mkRat (26492652543) 62500000000))),
    (.floor (0, 3, 7) true, ((mkRat (288839) 1000000))),
    (.floor (0, 3, 8) true, ((mkRat (133810980611) 250000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 9) false, ((mkRat (2576580417) 12500000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (4953) 12500))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (485731103) 500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (19063150359) 25000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (8501491) 10000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (166171053) 250000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (266093823) 500000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (1852720853) 3125000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (8354227) 15625000))),
    (.cap (3, 4, 8) false .box, ((mkRat (66834358443) 125000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (10509409) 15625000))),
    (.cap (3, 5, 8) false .box, ((mkRat (192062463721) 250000000000)))], #[⟨.relation (.fan (0, 4, 7) 6), [47, 33, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (9563) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [47, 37, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (9563) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [38, 10, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (196063) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 8, 5, 9, 45], ⟨areaIndex (0, 5, 7), true, ((mkRat (330467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [9, 13, 10, 11, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (157297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [24, 5, 28, 4, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (51981) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 6, 8⟩), [34, 0, 19, 59, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (69559) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [25, 8, 32, 4, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (65283) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [27, 9, 37, 4, 56], ⟨areaIndex (3, 4, 7), true, ((mkRat (310349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [27, 9, 37, 4, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (277541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [28, 58, 5, 39, 53], ⟨areaIndex (0, 5, 6), true, ((mkRat (104303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 8⟩), [33, 12, 34, 11, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (10853) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [24, 14, 34, 6, 26, 11, 47], ⟨areaIndex (3, 6, 8), true, ((mkRat (155831) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [63, 16, 37, 7, 27, 14, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (39337) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 8), [34, 5, 12, 62, 57, 28, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (6023) 25000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [12, 29, 41, 5, 16, 28, 54], ⟨areaIndex (0, 6, 9), true, ((mkRat (19269) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 4 8), [0, 41, 19, 70, 2, 35, 48], ⟨areaIndex (1, 6, 9), true, ((mkRat (74809) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 42, 63, 16, 6, 38, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (82089) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [61, 55, 43], ⟨areaIndex (0, 1, 6), false, ((mkRat (91909) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 1, 65], ⟨areaIndex (0, 1, 6), true, ((mkRat (290303) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [63, 4, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (90457) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [38, 64, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (463541) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [11, 12, 66], ⟨areaIndex (0, 7, 8), true, ((mkRat (29453) 100000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [22, 71, 41], ⟨areaIndex (1, 6, 8), true, ((mkRat (167809) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 68, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (85837) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 72, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (175089) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [43, 18, 8, 1, 74, 69], ⟨areaIndex (0, 5, 6), true, ((mkRat (124681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 8, false⟩, [43, 18, 8, 1, 2, 76], ⟨areaIndex (0, 5, 8), true, ((mkRat (135841) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 8, false⟩, [43, 18, 8, 1, 12, 78, 34], ⟨areaIndex (5, 6, 8), true, ((mkRat (193599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 9, false⟩, [43, 18, 8, 1, 70, 71, 35], ⟨areaIndex (5, 6, 9), true, ((mkRat (107073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [73, 21, 81, 1, 64, 20, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (116341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [46, 30, 70, 60, 77, 31, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (117579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [47, 33, 11, 69, 43, 44], ⟨areaIndex (0, 1, 6), false, ((mkRat (37861) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 38, 16, 64, 75, 79, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (165641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 5, true⟩, [54, 83, 67, 28, 5, 82], ⟨areaIndex (0, 5, 6), true, ((mkRat (69853) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [11, 12, 86], ⟨areaIndex (0, 7, 8), true, ((mkRat (303579) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 88, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (351641) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [28, 30, 84], ⟨areaIndex (3, 5, 9), true, ((mkRat (293073) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [37, 85, 40], ⟨areaIndex (4, 5, 7), true, ((mkRat (302341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [91, 8, 93, 4, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (71823) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [24, 90, 34, 75, 80, 11, 47], ⟨areaIndex (3, 6, 8), true, ((mkRat (9513) 50000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [91, 16, 37, 7, 27, 90, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (33313) 200000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [86, 27, 42, 24, 41, 91, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (97791) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 8), [34, 5, 12, 94, 76, 28, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (63381) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [12, 92, 41, 5, 16, 28, 54], ⟨areaIndex (0, 6, 9), true, ((mkRat (1532) 15625))⟩⟩,
    ⟨.relation (.six 6 9 0 1 4 8), [0, 41, 19, 99, 2, 35, 48], ⟨areaIndex (1, 6, 9), true, ((mkRat (4683) 31250))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 42, 91, 16, 75, 38, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (176679) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [91, 4, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (5039) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [80, 4, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (293561) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [22, 100, 41], ⟨areaIndex (1, 6, 8), true, ((mkRat (20991) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 96, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (70513) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 101, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (362679) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [37, 35, 97], ⟨areaIndex (4, 6, 7), true, ((mkRat (283791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 8, false⟩, [43, 18, 8, 1, 12, 104, 34], ⟨areaIndex (5, 6, 8), true, ((mkRat (38731) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 9, false⟩, [43, 18, 8, 1, 99, 100, 35], ⟨areaIndex (5, 6, 9), true, ((mkRat (107529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [87, 21, 89, 1, 64, 20, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (121331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [46, 30, 99, 60, 90, 31, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (59341) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [47, 107, 11, 98, 43, 44], ⟨areaIndex (0, 1, 6), false, ((mkRat (30007) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [47, 107, 11, 98, 4, 102], ⟨areaIndex (0, 3, 6), true, ((mkRat (109423) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 38, 16, 64, 102, 105, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (43177) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 5, true⟩, [54, 108, 95, 28, 5, 82], ⟨areaIndex (0, 5, 6), true, ((mkRat (139737) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [11, 12, 111], ⟨areaIndex (0, 7, 8), true, ((mkRat (152341) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 114, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (89677) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [28, 30, 109], ⟨areaIndex (3, 5, 9), true, ((mkRat (293529) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [37, 110, 40], ⟨areaIndex (4, 5, 7), true, ((mkRat (307331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [117, 8, 119, 4, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (365181) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [24, 116, 34, 102, 106, 11, 47], ⟨areaIndex (3, 6, 8), true, ((mkRat (205299) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [117, 16, 37, 103, 27, 116, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (87483) 500000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [111, 27, 42, 24, 41, 117, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (24803) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 8), [34, 5, 12, 120, 76, 28, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (127129) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [12, 118, 41, 5, 16, 28, 54], ⟨areaIndex (0, 6, 9), true, ((mkRat (98103) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 4 8), [0, 41, 19, 125, 2, 35, 48], ⟨areaIndex (1, 6, 9), true, ((mkRat (18733) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 42, 117, 16, 102, 38, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (181969) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [117, 4, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (410187) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [106, 4, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (599623) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [22, 126, 41], ⟨areaIndex (1, 6, 8), true, ((mkRat (41983) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 122, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (180483) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 127, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (367969) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [37, 35, 123], ⟨areaIndex (4, 6, 7), true, ((mkRat (71303) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 8, false⟩, [43, 18, 8, 1, 12, 130, 34], ⟨areaIndex (5, 6, 8), true, ((mkRat (193657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 9, false⟩, [43, 18, 8, 1, 125, 126, 35], ⟨areaIndex (5, 6, 9), true, ((mkRat (13443) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [112, 21, 115, 1, 64, 20, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (121597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [46, 30, 125, 113, 116, 31, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (118817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [47, 133, 11, 124, 43, 44], ⟨areaIndex (0, 1, 6), false, ((mkRat (598469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [47, 133, 11, 124, 4, 128], ⟨areaIndex (0, 3, 6), true, ((mkRat (55327) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 5, true⟩, [54, 134, 121, 28, 5, 82], ⟨areaIndex (0, 5, 6), true, ((mkRat (69869) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [21, 1, 140], ⟨areaIndex (0, 1, 6), true, ((mkRat (162869) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [11, 12, 137], ⟨areaIndex (0, 7, 8), true, ((mkRat (304817) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [28, 30, 135], ⟨areaIndex (3, 5, 9), true, ((mkRat (36693) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [37, 136, 40], ⟨areaIndex (4, 5, 7), true, ((mkRat (307597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [131, 8, 144, 4, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (36571) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [131, 16, 37, 129, 27, 142, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (3541) 20000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [137, 27, 42, 24, 41, 131, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (24907) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 8), [34, 5, 12, 145, 76, 28, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (127161) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [12, 143, 41, 5, 16, 28, 54], ⟨areaIndex (0, 6, 9), true, ((mkRat (19621) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 42, 131, 16, 128, 38, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (182989) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [131, 4, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (82489) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [132, 4, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (604913) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 146, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (7261) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 150, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (368989) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [37, 35, 147], ⟨areaIndex (4, 6, 7), true, ((mkRat (71407) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [138, 21, 140, 1, 64, 20, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (121677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [46, 30, 149, 139, 142, 31, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (118833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [47, 155, 11, 148, 43, 44], ⟨areaIndex (0, 1, 6), false, ((mkRat (29899) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [47, 155, 11, 148, 4, 151], ⟨areaIndex (0, 3, 6), true, ((mkRat (111007) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [11, 12, 157], ⟨areaIndex (0, 7, 8), true, ((mkRat (304833) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [37, 156, 40], ⟨areaIndex (4, 5, 7), true, ((mkRat (307677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [153, 8, 161, 4, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (366023) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [153, 16, 37, 152, 27, 160, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (44521) 250000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [157, 27, 42, 24, 41, 153, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (99993) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 8), [34, 5, 12, 162, 76, 28, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (6359) 25000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 42, 153, 16, 151, 38, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (22933) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [153, 4, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (414529) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [154, 4, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (605933) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 163, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (91021) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 166, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (46183) 125000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [37, 35, 164], ⟨areaIndex (4, 6, 7), true, ((mkRat (285993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [158, 21, 140, 1, 64, 20, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (1217) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [46, 30, 149, 159, 160, 31, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (23767) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [47, 171, 11, 165, 4, 167], ⟨areaIndex (0, 3, 6), true, ((mkRat (3479) 15625))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [11, 12, 173], ⟨areaIndex (0, 7, 8), true, ((mkRat (60967) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [37, 172, 40], ⟨areaIndex (4, 5, 7), true, ((mkRat (3077) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [169, 8, 176, 4, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (4577) 12500))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [169, 16, 37, 168, 27, 175, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (44593) 250000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [173, 27, 42, 24, 41, 169, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (100173) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 8), [34, 5, 12, 177, 76, 28, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (254377) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 42, 169, 16, 167, 38, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (91903) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [169, 4, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (415563) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [170, 4, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (75801) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 178, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (91093) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 181, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (184903) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [37, 35, 179], ⟨areaIndex (4, 6, 7), true, ((mkRat (286173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [46, 30, 149, 174, 175, 31, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (29709) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [47, 186, 11, 180, 43, 44], ⟨areaIndex (0, 1, 6), false, ((mkRat (597339) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [11, 12, 187], ⟨areaIndex (0, 7, 8), true, ((mkRat (76209) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [184, 16, 37, 183, 27, 189, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (178479) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 42, 184, 16, 182, 38, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (3679) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [184, 4, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (415851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [185, 4, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (2427) 4000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 190, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (364479) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 191, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (7399) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [188, 21, 140, 1, 64, 20, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (121731) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [37, 196, 40], ⟨areaIndex (4, 5, 7), true, ((mkRat (307731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [194, 8, 197, 4, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (91559) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [194, 16, 37, 193, 27, 189, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (178541) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [187, 27, 42, 24, 41, 194, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (50121) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 8), [34, 5, 12, 198, 76, 28, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (127193) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 42, 194, 16, 192, 38, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (183993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [195, 4, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (303447) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 199, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (364541) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 202, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (369993) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [37, 35, 200], ⟨areaIndex (4, 6, 7), true, ((mkRat (143121) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [47, 206, 11, 201, 43, 44], ⟨areaIndex (0, 1, 6), false, ((mkRat (597257) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [204, 16, 37, 203, 27, 189, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (17857) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [204, 4, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (20801) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [205, 4, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (606937) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 208, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (36457) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [207, 21, 140, 1, 64, 20, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (24347) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [37, 212, 40], ⟨areaIndex (4, 5, 7), true, ((mkRat (61547) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [211, 8, 213, 4, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (293) 800))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [211, 16, 37, 210, 27, 189, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (8929) 50000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [187, 27, 42, 24, 41, 211, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (50129) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 8), [34, 5, 12, 214, 76, 28, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (63597) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 42, 211, 16, 209, 38, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (92011) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 215, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (18229) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 218, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (185011) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [37, 35, 216], ⟨areaIndex (4, 6, 7), true, ((mkRat (143129) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [47, 221, 11, 217, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (117723) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 9 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 76 (0, 4, 8) false, [((mkRat (-463541) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 8) false, [((mkRat (-347) 500), []), (1, [0, 10])]⟩,
    ⟨.endpoint 23 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 219 (3, 4, 7) false, [((mkRat (-68229) 50000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 220 (3, 4, 8) false, [((mkRat (-685011) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 19 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 34 (4, 6, 8) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 141 (0, 1, 6) false, [((mkRat (-162869) 500000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 215 (3, 7, 9) true, [((mkRat (-8929) 50000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 42 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 27 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 37 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 218 (3, 8, 9) true, [((mkRat (-92011) 500000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 28 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 8 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 11 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 217 (0, 4, 6) false, [((mkRat (-63597) 250000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 222 (0, 4, 6) false, [((mkRat (117723) 250000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 213 (4, 5, 7) true, [((mkRat (-61547) 200000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 40 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 41 (6, 8, 9) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 7, 4, 1) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [0, 3]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 36 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 31 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.relation (.quad (0, 7, 8, 9) [6] false), [((mkRat (-449) 1000), []), (1, [8, 11]), (-1, [9, 10]), (1, [10, 13]), (-1, [11, 12])]⟩],
    [⟨0, 2, true, ((mkRat (25577) 250000))⟩,
    ⟨1, 8, true, ((mkRat (16877) 20000))⟩,
    ⟨2, 10, true, ((mkRat (168363) 250000))⟩,
    ⟨3, 0, true, ((mkRat (793509) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (347) 500))⟩,
    ⟨4, 1, false, ((mkRat (454471) 500000))⟩,
    ⟨5, 9, true, ((mkRat (303983) 500000))⟩,
    ⟨6, 11, true, ((mkRat (15433) 20000))⟩,
    ⟨7, 0, false, ((mkRat (198947) 200000))⟩,
    ⟨8, 4, true, ((mkRat (23373) 250000))⟩,
    ⟨9, 7, false, ((mkRat (265781) 500000))⟩,
    ⟨10, 6, true, ((mkRat (163731) 500000))⟩,
    ⟨11, 12, false, ((mkRat (759179) 1000000))⟩,
    ⟨12, 11, true, ((mkRat (200833) 250000))⟩,
    ⟨13, 12, true, ((mkRat (529811) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (163339) 200000))⟩,
    ⟨15, 12, false, ((mkRat (362441) 500000))⟩,
    ⟨16, 7, true, ((mkRat (155701) 500000))⟩,
    ⟨17, 4, false, ((mkRat (180949) 1000000))⟩,
    ⟨17, 5, true, ((mkRat (235327) 500000))⟩,
    ⟨18, 6, false, ((mkRat (9017) 12500))⟩,
    ⟨19, 6, true, ((mkRat (341269) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (681519) 1000000))⟩,
    ⟨21, 5, false, ((mkRat (171721) 250000))⟩,
    ⟨22, 13, true, ((mkRat (79917) 125000))⟩,
    ⟨23, 12, false, ((mkRat (700033) 1000000))⟩,
    ⟨24, 3, false, ((mkRat (15849) 40000))⟩,
    ⟨25, 8, true, ((mkRat (86873) 100000))⟩,
    ⟨26, 5, false, ((mkRat (83511) 125000))⟩,
    ⟨3, 10, true, ((mkRat (697673) 1000000))⟩,
    ⟨27, 3, true, ((mkRat (70119) 250000))⟩,
    ⟨4, 1, false, ((mkRat (898571) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (152251) 250000))⟩,
    ⟨28, 9, false, ((mkRat (421733) 500000))⟩,
    ⟨7, 0, false, ((mkRat (968487) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (48013) 500000))⟩,
    ⟨9, 7, false, ((mkRat (265199) 500000))⟩,
    ⟨12, 11, true, ((mkRat (407443) 500000))⟩,
    ⟨13, 12, true, ((mkRat (265499) 500000))⟩,
    ⟨14, 13, false, ((mkRat (816247) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (334959) 1000000))⟩,
    ⟨17, 3, true, ((mkRat (56587) 200000))⟩,
    ⟨17, 4, false, ((mkRat (85857) 500000))⟩,
    ⟨17, 5, true, ((mkRat (477067) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (349159) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (681049) 1000000))⟩,
    ⟨22, 13, true, ((mkRat (643431) 1000000))⟩,
    ⟨23, 12, false, ((mkRat (682307) 1000000))⟩,
    ⟨24, 2, false, ((mkRat (30517) 125000))⟩,
    ⟨25, 8, true, ((mkRat (879541) 1000000))⟩,
    ⟨26, 5, false, ((mkRat (658917) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (76187) 200000))⟩,
    ⟨0, 2, true, ((mkRat (103497) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (716581) 1000000))⟩,
    ⟨27, 3, true, ((mkRat (144039) 500000))⟩,
    ⟨4, 1, false, ((mkRat (111737) 125000))⟩,
    ⟨29, 10, false, ((mkRat (10929) 12500))⟩,
    ⟨5, 9, true, ((mkRat (615603) 1000000))⟩,
    ⟨28, 9, false, ((mkRat (841363) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (958893) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (48493) 500000))⟩,
    ⟨30, 1, true, ((mkRat (386029) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (65511) 125000))⟩,
    ⟨12, 11, true, ((mkRat (821353) 1000000))⟩,
    ⟨13, 12, true, ((mkRat (268867) 500000))⟩,
    ⟨14, 13, false, ((mkRat (406869) 500000))⟩,
    ⟨16, 7, true, ((mkRat (338433) 1000000))⟩,
    ⟨17, 3, true, ((mkRat (28833) 100000))⟩,
    ⟨17, 4, false, ((mkRat (2101) 12500))⟩,
    ⟨17, 5, true, ((mkRat (47949) 100000))⟩,
    ⟨19, 6, true, ((mkRat (10999) 31250))⟩,
    ⟨20, 6, false, ((mkRat (678549) 1000000))⟩,
    ⟨22, 13, true, ((mkRat (648913) 1000000))⟩,
    ⟨23, 12, false, ((mkRat (135731) 200000))⟩,
    ⟨24, 2, false, ((mkRat (119203) 500000))⟩,
    ⟨24, 3, false, ((mkRat (15817) 40000))⟩,
    ⟨25, 8, true, ((mkRat (110779) 125000))⟩,
    ⟨31, 9, false, ((mkRat (832251) 1000000))⟩,
    ⟨26, 5, false, ((mkRat (163363) 250000))⟩],
    [((mkRat (793509) 1000000), (mkRat (958893) 1000000)), ((mkRat (386029) 1000000), (mkRat (111737) 125000)), ((mkRat (103497) 1000000), (mkRat (119203) 500000)), ((mkRat (28833) 100000), (mkRat (15817) 40000)), ((mkRat (48493) 500000), (mkRat (2101) 12500)), ((mkRat (47949) 100000), (mkRat (163363) 250000)), ((mkRat (10999) 31250), (mkRat (678549) 1000000)), ((mkRat (338433) 1000000), (mkRat (65511) 125000)), ((mkRat (110779) 125000), 1), ((mkRat (615603) 1000000), (mkRat (832251) 1000000)), ((mkRat (716581) 1000000), (mkRat (10929) 12500)), ((mkRat (821353) 1000000), 1), ((mkRat (268867) 500000), (mkRat (135731) 200000)), ((mkRat (648913) 1000000), (mkRat (406869) 500000))]⟩⟩

def bittt_node_rmmpppppmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-2746366997) 6250000000)),
    .box (0, 3, 6) true ((mkRat (-88331423553) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-48711757607) 100000000000)),
    .box (0, 4, 6) false ((mkRat (-723652513) 5000000000)),
    .box (0, 4, 9) false ((mkRat (-4319233027) 20000000000)),
    .box (0, 5, 7) false ((mkRat (-89079573) 312500000)),
    .box (0, 5, 8) false ((mkRat (-17551342369) 100000000000)),
    .box (0, 5, 9) false ((mkRat (-6053249631) 50000000000)),
    .box (0, 7, 9) true ((mkRat (-10276163411) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-119269743191) 500000000000)),
    .box (1, 3, 5) false ((mkRat (-37624661) 1562500000)),
    .box (1, 3, 9) true ((mkRat (-38725178229) 500000000000)),
    .box (1, 5, 6) true ((mkRat (849799747) 31250000000)),
    .box (1, 5, 7) true ((mkRat (-11777569343) 125000000000)),
    .box (1, 5, 8) true ((mkRat (-103062663301) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-25504857579) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-59025786639) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-202862166593) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-469456257) 20000000000)),
    .box (1, 8, 9) false ((mkRat (339244223) 125000000000)),
    .box (2, 4, 5) true ((mkRat (-38526848263) 250000000000)),
    .box (2, 4, 9) false ((mkRat (32697687977) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-374012394717) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-337509443477) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-214170969887) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (74164860621) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-81049948213) 1000000000000)),
    .box (2, 8, 9) true ((mkRat (9765813753) 125000000000)),
    .box (3, 4, 5) true ((mkRat (-16910474683) 50000000000)),
    .box (3, 5, 8) false ((mkRat (-183666672983) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-37411832301) 250000000000)),
    .box (3, 6, 8) false ((mkRat (-106421189339) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (1910040059) 100000000000)),
    .box (4, 5, 7) true ((mkRat (-208225080641) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-45831316861) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-31187231189) 250000000000)),
    .box (4, 6, 9) true ((mkRat (1583729749) 50000000000)),
    .box (6, 7, 9) true ((mkRat (33983342181) 1000000000000)),
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .capacity ⟨(0, 1, 9), [5], 6, ((0, 6, 9), true)⟩ false ((mkRat (130151505783) 200000000000)),
    .capacity ⟨(0, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (296873563721) 500000000000)),
    .capacity ⟨(0, 7, 8), [6], 9, ((0, 8, 9), true)⟩ true ((mkRat (558870586657) 1000000000000)),
    .capacity ⟨(1, 4, 7), [], 9, ((1, 7, 9), false)⟩ false ((mkRat (5536789601) 20000000000)),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true),
    .mesh (0, 1, 7, 9, 5, 6) true],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (793509) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 1, 8) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (213348384303) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (18114566149) 20000000000))),
    (.floor (0, 3, 5) true, ((mkRat (2746366997) 6250000000))),
    (.floor (0, 3, 7) true, ((mkRat (377197) 1000000))),
    (.floor (0, 3, 8) true, ((mkRat (3830686663) 6250000000))),
    (.floor (0, 3, 9) true, ((mkRat (48711757607) 100000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 9) false, ((mkRat (4319233027) 20000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (15166810581) 40000000000))),
    (.cap (0, 1, 5) false .box, ((mkRat (2014634193) 12500000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (958893) 1000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (82250318701) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (63749928951) 100000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (364377) 500000))),
    (.cap (3, 4, 7) false .box, ((mkRat (25931617959) 50000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (52534179297) 100000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (164518766139) 250000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (381149979901) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (110995852817) 250000000000)))], #[⟨.relation (.fan (0, 1, 7) 9), [41, 22, 17], ⟨areaIndex (0, 1, 9), false, ((mkRat (586893) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [41, 22, 5], ⟨areaIndex (0, 7, 9), false, ((mkRat (439197) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [42, 29, 14], ⟨areaIndex (0, 4, 6), false, ((mkRat (56313) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [42, 33, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (56313) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [34, 13, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (401961) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [45, 25, 33], ⟨areaIndex (3, 7, 9), false, ((mkRat (332633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [12, 2, 11, 3, 39], ⟨areaIndex (0, 5, 7), true, ((mkRat (186039) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [24, 1, 19, 6, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (254233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [32, 1, 19, 12, 43], ⟨areaIndex (1, 4, 7), true, ((mkRat (141943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [25, 12, 33, 6, 53], ⟨areaIndex (3, 4, 7), true, ((mkRat (1032) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [26, 56, 7, 35, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (114681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 8⟩), [29, 15, 30, 14, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (11519) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [59, 3, 58, 8, 42], ⟨areaIndex (1, 3, 7), true, ((mkRat (197767) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [58, 17, 22, 12, 41], ⟨areaIndex (4, 7, 9), true, ((mkRat (1697) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [32, 4, 19, 16, 43], ⟨areaIndex (1, 7, 8), true, ((mkRat (141943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [25, 17, 63, 10, 53], ⟨areaIndex (3, 7, 9), true, ((mkRat (17503) 100000))⟩⟩,
    ⟨.relation (.six 0 1 3 4 7 9), [63, 0, 65, 1, 25, 3, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (360463) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [66, 18, 63, 9, 25, 16, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (39541) 200000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 5), [6, 21, 11, 62, 7, 58, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (366939) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [6, 22, 25, 3, 10, 58, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (31549) 100000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [6, 22, 25, 3, 10, 58, 53], ⟨areaIndex (1, 3, 7), true, ((mkRat (510349) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 8 9), [9, 22, 18, 70, 10, 64, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (22631) 125000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 5 9), [68, 22, 27, 58, 25, 21, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (136773) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [3, 25, 22, 6, 17, 57, 45], ⟨areaIndex (0, 1, 9), true, ((mkRat (446757) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [3, 25, 22, 6, 17, 57, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (78959) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [16, 25, 38, 6, 18, 74, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (279619) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 5 7 9), [21, 25, 36, 57, 22, 68, 45], ⟨areaIndex (1, 5, 9), true, ((mkRat (20177) 125000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [61, 25, 38, 23, 37, 74, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (13343) 125000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [15, 27, 37, 7, 18, 26, 48], ⟨areaIndex (0, 6, 9), true, ((mkRat (6187) 62500))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 71, 19, 10, 4, 25, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (251539) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 7 9), [22, 54, 75, 19, 73, 32, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (109433) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 4 8), [1, 37, 19, 78, 4, 31, 43], ⟨areaIndex (1, 6, 9), true, ((mkRat (4887) 31250))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 5), [0, 36, 7, 22, 40, 55, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (139007) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 5), [1, 36, 11, 22, 2, 63, 51], ⟨areaIndex (1, 4, 5), true, ((mkRat (12721) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 38, 74, 18, 8, 80, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (39447) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [83, 11, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (35971) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [20, 2, 60], ⟨areaIndex (0, 1, 6), true, ((mkRat (300681) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [74, 6, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (23901) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [63, 69, 75], ⟨areaIndex (0, 4, 7), true, ((mkRat (703717) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [80, 69, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (517923) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 78, 77], ⟨areaIndex (0, 7, 9), true, ((mkRat (18671) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [67, 79, 22], ⟨areaIndex (1, 3, 7), true, ((mkRat (135561) 250000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [22, 76, 36], ⟨areaIndex (1, 5, 7), true, ((mkRat (43427) 125000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [22, 81, 77], ⟨areaIndex (1, 6, 7), true, ((mkRat (11129) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 67, 63], ⟨areaIndex (3, 4, 7), true, ((mkRat (399313) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [63, 72, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (338381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [39, 83, 11, 2, 3, 88], ⟨areaIndex (0, 5, 7), true, ((mkRat (374461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [39, 83, 11, 2, 87, 91, 94], ⟨areaIndex (3, 5, 7), true, ((mkRat (227747) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 1, 4, true⟩, [41, 92, 96, 2, 85, 58], ⟨areaIndex (1, 4, 5), true, ((mkRat (118027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 4, false⟩, [41, 93, 14, 86, 85, 42], ⟨areaIndex (0, 4, 6), false, ((mkRat (102337) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [41, 22, 90, 73, 41], ⟨areaIndex (0, 1, 9), false, ((mkRat (567157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [41, 22, 90, 73, 85, 42], ⟨areaIndex (0, 4, 9), false, ((mkRat (79367) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 7, true⟩, [41, 22, 90, 73, 88, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (14059) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [41, 22, 90, 73, 89, 19, 32], ⟨areaIndex (4, 8, 9), true, ((mkRat (134211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 4, 5, false⟩, [42, 102, 90, 69, 11, 95], ⟨areaIndex (4, 5, 9), true, ((mkRat (14251) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [43, 103, 18, 69, 87, 94, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (109371) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [45, 102, 105, 25, 0, 85, 3], ⟨areaIndex (0, 1, 9), true, ((mkRat (24671) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [45, 102, 105, 25, 7, 11, 96], ⟨areaIndex (0, 5, 9), true, ((mkRat (54649) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [45, 102, 105, 25, 82, 98, 92], ⟨areaIndex (1, 5, 9), true, ((mkRat (16371) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [46, 103, 84, 25, 6, 89], ⟨areaIndex (0, 4, 9), true, ((mkRat (80769) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 3, false⟩, [49, 36, 102, 104, 6, 7, 87], ⟨areaIndex (0, 3, 9), true, ((mkRat (109897) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [98, 11, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (304027) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [22, 106, 90], ⟨areaIndex (0, 1, 7), true, ((mkRat (221289) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [102, 109, 90], ⟨areaIndex (0, 4, 7), true, ((mkRat (183571) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [103, 109, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (550287) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [105, 79, 22], ⟨areaIndex (1, 3, 7), true, ((mkRat (563281) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 7) 9), [22, 108, 36], ⟨areaIndex (1, 5, 7), true, ((mkRat (34971) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 84, 103], ⟨areaIndex (3, 4, 8), true, ((mkRat (212223) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [102, 31, 77], ⟨areaIndex (4, 6, 7), true, ((mkRat (39027) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [103, 31, 37], ⟨areaIndex (4, 6, 8), true, ((mkRat (320211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [117, 111, 19, 6, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (6691) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [32, 111, 19, 113, 43], ⟨areaIndex (1, 4, 7), true, ((mkRat (151471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [119, 6, 46, 99, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (11761) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [25, 114, 103, 6, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (65761) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 8⟩), [118, 15, 119, 14, 99], ⟨areaIndex (6, 7, 8), true, ((mkRat (143681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [121, 90, 22, 113, 41], ⟨areaIndex (4, 7, 9), true, ((mkRat (23681) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [25, 90, 125, 110, 101], ⟨areaIndex (3, 7, 9), true, ((mkRat (233961) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 3 5 7 9), [97, 123, 36, 6, 126, 11, 42], ⟨areaIndex (3, 5, 9), true, ((mkRat (38869) 125000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 5), [6, 116, 11, 115, 7, 121, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (113591) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [112, 25, 22, 6, 90, 120, 100], ⟨areaIndex (3, 4, 7), true, ((mkRat (469877) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 5 7 9), [116, 25, 36, 120, 22, 128, 45], ⟨areaIndex (1, 5, 9), true, ((mkRat (8167) 40000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [124, 25, 38, 122, 37, 129, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (32359) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [15, 127, 37, 7, 18, 26, 48], ⟨areaIndex (0, 6, 9), true, ((mkRat (10289) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [130, 2, 107], ⟨areaIndex (0, 1, 9), true, ((mkRat (515771) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 132, 131], ⟨areaIndex (0, 7, 9), true, ((mkRat (162663) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [41, 22, 134, 133, 6, 120, 45], ⟨areaIndex (3, 4, 9), false, ((mkRat (91027) 1000000))⟩⟩]⟩, .interval 25 135⟩

def bittt_node_rmmpppppmpStage0Input : Box := [((mkRat (703373) 1000000), 1), ((mkRat (74921) 200000), (mkRat (909019) 1000000)), ((mkRat (51143) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (4953) 12500)), ((mkRat (93) 1000), (mkRat (11337) 62500)), ((mkRat (93783) 200000), (mkRat (69137) 100000)), ((mkRat (4541) 15625), (mkRat (14733) 20000)), ((mkRat (310159) 1000000), (mkRat (153823) 250000)), ((mkRat (210919) 250000), 1), ((mkRat (5371) 10000), (mkRat (421927) 500000)), ((mkRat (589789) 1000000), (mkRat (218649) 250000)), ((mkRat (188093) 250000), 1), ((mkRat (26487) 50000), (mkRat (165283) 200000)), ((mkRat (604283) 1000000), (mkRat (816711) 1000000))]

def bittt_node_rmmpppppmpStage0Facts0 : List SFact := (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmmpppppmpStage0SignData1 : List SignStep := (bittt_node_rmmpppppmpStage0.signs.drop 0).take 8
def bittt_node_rmmpppppmpStage0Facts1 : List SFact := bittt_node_rmmpppppmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmpStage0Facts0
theorem bittt_node_rmmpppppmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts0 bittt_node_rmmpppppmpStage0SignData1 = some bittt_node_rmmpppppmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0SignData2 : List SignStep := (bittt_node_rmmpppppmpStage0.signs.drop 8).take 8
def bittt_node_rmmpppppmpStage0Facts2 : List SFact := bittt_node_rmmpppppmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmpStage0Facts1
theorem bittt_node_rmmpppppmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts1 bittt_node_rmmpppppmpStage0SignData2 = some bittt_node_rmmpppppmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0SignData3 : List SignStep := (bittt_node_rmmpppppmpStage0.signs.drop 16).take 8
def bittt_node_rmmpppppmpStage0Facts3 : List SFact := bittt_node_rmmpppppmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmpStage0Facts2
theorem bittt_node_rmmpppppmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts2 bittt_node_rmmpppppmpStage0SignData3 = some bittt_node_rmmpppppmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0SignData4 : List SignStep := (bittt_node_rmmpppppmpStage0.signs.drop 24).take 8
def bittt_node_rmmpppppmpStage0Facts4 : List SFact := bittt_node_rmmpppppmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmpStage0Facts3
theorem bittt_node_rmmpppppmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts3 bittt_node_rmmpppppmpStage0SignData4 = some bittt_node_rmmpppppmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0SignData5 : List SignStep := (bittt_node_rmmpppppmpStage0.signs.drop 32).take 8
def bittt_node_rmmpppppmpStage0Facts5 : List SFact := bittt_node_rmmpppppmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmpStage0Facts4
theorem bittt_node_rmmpppppmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts4 bittt_node_rmmpppppmpStage0SignData5 = some bittt_node_rmmpppppmpStage0Facts5 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0SignData6 : List SignStep := (bittt_node_rmmpppppmpStage0.signs.drop 40).take 3
def bittt_node_rmmpppppmpStage0Facts6 : List SFact := bittt_node_rmmpppppmpStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmpStage0Facts5
theorem bittt_node_rmmpppppmpStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts5 bittt_node_rmmpppppmpStage0SignData6 = some bittt_node_rmmpppppmpStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts0 bittt_node_rmmpppppmpStage0.signs = some bittt_node_rmmpppppmpStage0Facts6 := by
  let chunks := bittt_node_rmmpppppmpStage0SignData1 ++ (bittt_node_rmmpppppmpStage0SignData2 ++ (bittt_node_rmmpppppmpStage0SignData3 ++ (bittt_node_rmmpppppmpStage0SignData4 ++ (bittt_node_rmmpppppmpStage0SignData5 ++ (bittt_node_rmmpppppmpStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmmpppppmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts0 steps = some bittt_node_rmmpppppmpStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmmpppppmpStage0Signs1_checked (replaySigns_compose bittt_node_rmmpppppmpStage0Signs2_checked (replaySigns_compose bittt_node_rmmpppppmpStage0Signs3_checked (replaySigns_compose bittt_node_rmmpppppmpStage0Signs4_checked (replaySigns_compose bittt_node_rmmpppppmpStage0Signs5_checked (bittt_node_rmmpppppmpStage0Signs6_checked))))))

theorem bittt_node_rmmpppppmpStage0Seeds0_checked :
    (listSlice bittt_node_rmmpppppmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Seeds1_checked :
    (listSlice bittt_node_rmmpppppmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Seeds2_checked :
    (listSlice bittt_node_rmmpppppmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Seeds3_checked :
    (listSlice bittt_node_rmmpppppmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Seeds4_checked :
    (listSlice bittt_node_rmmpppppmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Seeds5_checked :
    (listSlice bittt_node_rmmpppppmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Seeds6_checked :
    (listSlice bittt_node_rmmpppppmpStage0.area.seeds (48,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Seeds_checked : bittt_node_rmmpppppmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppmpStage0Seeds0_checked, bittt_node_rmmpppppmpStage0Seeds1_checked, bittt_node_rmmpppppmpStage0Seeds2_checked, bittt_node_rmmpppppmpStage0Seeds3_checked, bittt_node_rmmpppppmpStage0Seeds4_checked, bittt_node_rmmpppppmpStage0Seeds5_checked, bittt_node_rmmpppppmpStage0Seeds6_checked]

def bittt_node_rmmpppppmpStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (11270363267) 12500000000))⟩,
    ⟨35, true, ((mkRat (26492652543) 62500000000))⟩,
    ⟨37, true, ((mkRat (288839) 1000000))⟩,
    ⟨38, true, ((mkRat (133810980611) 250000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (2576580417) 12500000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (4953) 12500))⟩,
    ⟨17, false, (1)⟩,
    ⟨34, false, ((mkRat (485731103) 500000000))⟩,
    ⟨39, false, ((mkRat (19063150359) 25000000000))⟩,
    ⟨47, false, ((mkRat (8501491) 10000000))⟩,
    ⟨48, false, ((mkRat (166171053) 250000000))⟩,
    ⟨79, false, ((mkRat (266093823) 500000000))⟩,
    ⟨345, false, ((mkRat (1852720853) 3125000000))⟩,
    ⟨347, false, ((mkRat (8354227) 15625000))⟩,
    ⟨348, false, ((mkRat (66834358443) 125000000000))⟩,
    ⟨357, false, ((mkRat (10509409) 15625000))⟩,
    ⟨358, false, ((mkRat (192062463721) 250000000000))⟩,
    ⟨46, false, ((mkRat (9563) 20000))⟩,
    ⟨49, false, ((mkRat (9563) 20000))⟩,
    ⟨48, true, ((mkRat (196063) 500000))⟩,
    ⟨57, true, ((mkRat (330467) 1000000))⟩,
    ⟨46, true, ((mkRat (157297) 1000000))⟩,
    ⟨36, true, ((mkRat (51981) 250000))⟩,
    ⟨146, true, ((mkRat (69559) 500000))⟩,
    ⟨345, true, ((mkRat (65283) 200000))⟩,
    ⟨347, true, ((mkRat (310349) 1000000))⟩,
    ⟨49, true, ((mkRat (277541) 1000000))⟩,
    ⟨56, true, ((mkRat (104303) 1000000))⟩,
    ⟨678, true, ((mkRat (10853) 100000))⟩,
    ⟨368, true, ((mkRat (155831) 1000000))⟩,
    ⟨379, true, ((mkRat (39337) 250000))⟩,
    ⟨46, true, ((mkRat (6023) 25000))⟩,
    ⟨69, true, ((mkRat (19269) 200000))⟩,
    ⟨169, true, ((mkRat (74809) 500000))⟩,
    ⟨389, true, ((mkRat (82089) 500000))⟩,
    ⟨16, false, ((mkRat (91909) 125000))⟩,
    ⟨16, true, ((mkRat (290303) 1000000))⟩,
    ⟨37, true, ((mkRat (90457) 250000))⟩,
    ⟨48, true, ((mkRat (463541) 1000000))⟩,
    ⟨78, true, ((mkRat (29453) 100000))⟩,
    ⟨168, true, ((mkRat (167809) 500000))⟩,
    ⟨347, true, ((mkRat (85837) 250000))⟩,
    ⟨348, true, ((mkRat (175089) 500000))⟩,
    ⟨56, true, ((mkRat (124681) 1000000))⟩,
    ⟨58, true, ((mkRat (135841) 500000))⟩,
    ⟨568, true, ((mkRat (193599) 1000000))⟩,
    ⟨569, true, ((mkRat (107073) 1000000))⟩,
    ⟨459, true, ((mkRat (116341) 1000000))⟩,
    ⟨678, true, ((mkRat (117579) 1000000))⟩,
    ⟨16, false, ((mkRat (37861) 62500))⟩,
    ⟨379, true, ((mkRat (165641) 1000000))⟩,
    ⟨56, true, ((mkRat (69853) 500000))⟩,
    ⟨78, true, ((mkRat (303579) 1000000))⟩,
    ⟨347, true, ((mkRat (351641) 1000000))⟩,
    ⟨359, true, ((mkRat (293073) 1000000))⟩,
    ⟨457, true, ((mkRat (302341) 1000000))⟩,
    ⟨345, true, ((mkRat (71823) 200000))⟩,
    ⟨368, true, ((mkRat (9513) 50000))⟩,
    ⟨379, true, ((mkRat (33313) 200000))⟩,
    ⟨679, true, ((mkRat (97791) 1000000))⟩,
    ⟨46, true, ((mkRat (63381) 250000))⟩,
    ⟨69, true, ((mkRat (1532) 15625))⟩,
    ⟨169, true, ((mkRat (4683) 31250))⟩,
    ⟨389, true, ((mkRat (176679) 1000000))⟩,
    ⟨37, true, ((mkRat (5039) 12500))⟩,
    ⟨38, true, ((mkRat (293561) 500000))⟩,
    ⟨168, true, ((mkRat (20991) 62500))⟩,
    ⟨347, true, ((mkRat (70513) 200000))⟩,
    ⟨348, true, ((mkRat (362679) 1000000))⟩,
    ⟨467, true, ((mkRat (283791) 1000000))⟩,
    ⟨568, true, ((mkRat (38731) 200000))⟩,
    ⟨569, true, ((mkRat (107529) 1000000))⟩,
    ⟨459, true, ((mkRat (121331) 1000000))⟩,
    ⟨678, true, ((mkRat (59341) 500000))⟩,
    ⟨16, false, ((mkRat (30007) 50000))⟩,
    ⟨36, true, ((mkRat (109423) 500000))⟩,
    ⟨379, true, ((mkRat (43177) 250000))⟩,
    ⟨56, true, ((mkRat (139737) 1000000))⟩,
    ⟨78, true, ((mkRat (152341) 500000))⟩,
    ⟨347, true, ((mkRat (89677) 250000))⟩,
    ⟨359, true, ((mkRat (293529) 1000000))⟩,
    ⟨457, true, ((mkRat (307331) 1000000))⟩,
    ⟨345, true, ((mkRat (365181) 1000000))⟩,
    ⟨368, true, ((mkRat (205299) 1000000))⟩,
    ⟨379, true, ((mkRat (87483) 500000))⟩,
    ⟨679, true, ((mkRat (24803) 250000))⟩,
    ⟨46, true, ((mkRat (127129) 500000))⟩,
    ⟨69, true, ((mkRat (98103) 1000000))⟩,
    ⟨169, true, ((mkRat (18733) 125000))⟩,
    ⟨389, true, ((mkRat (181969) 1000000))⟩,
    ⟨37, true, ((mkRat (410187) 1000000))⟩,
    ⟨38, true, ((mkRat (599623) 1000000))⟩,
    ⟨168, true, ((mkRat (41983) 125000))⟩,
    ⟨347, true, ((mkRat (180483) 500000))⟩,
    ⟨348, true, ((mkRat (367969) 1000000))⟩,
    ⟨467, true, ((mkRat (71303) 250000))⟩,
    ⟨568, true, ((mkRat (193657) 1000000))⟩,
    ⟨569, true, ((mkRat (13443) 125000))⟩,
    ⟨459, true, ((mkRat (121597) 1000000))⟩,
    ⟨678, true, ((mkRat (118817) 1000000))⟩,
    ⟨16, false, ((mkRat (598469) 1000000))⟩,
    ⟨36, true, ((mkRat (55327) 250000))⟩,
    ⟨56, true, ((mkRat (69869) 500000))⟩,
    ⟨16, true, ((mkRat (162869) 500000))⟩,
    ⟨78, true, ((mkRat (304817) 1000000))⟩,
    ⟨359, true, ((mkRat (36693) 125000))⟩,
    ⟨457, true, ((mkRat (307597) 1000000))⟩,
    ⟨345, true, ((mkRat (36571) 100000))⟩,
    ⟨379, true, ((mkRat (3541) 20000))⟩,
    ⟨679, true, ((mkRat (24907) 250000))⟩,
    ⟨46, true, ((mkRat (127161) 500000))⟩,
    ⟨69, true, ((mkRat (19621) 200000))⟩,
    ⟨389, true, ((mkRat (182989) 1000000))⟩,
    ⟨37, true, ((mkRat (82489) 200000))⟩,
    ⟨38, true, ((mkRat (604913) 1000000))⟩,
    ⟨347, true, ((mkRat (7261) 20000))⟩,
    ⟨348, true, ((mkRat (368989) 1000000))⟩,
    ⟨467, true, ((mkRat (71407) 250000))⟩,
    ⟨459, true, ((mkRat (121677) 1000000))⟩,
    ⟨678, true, ((mkRat (118833) 1000000))⟩,
    ⟨16, false, ((mkRat (29899) 50000))⟩,
    ⟨36, true, ((mkRat (111007) 500000))⟩,
    ⟨78, true, ((mkRat (304833) 1000000))⟩,
    ⟨457, true, ((mkRat (307677) 1000000))⟩,
    ⟨345, true, ((mkRat (366023) 1000000))⟩,
    ⟨379, true, ((mkRat (44521) 250000))⟩,
    ⟨679, true, ((mkRat (99993) 1000000))⟩,
    ⟨46, true, ((mkRat (6359) 25000))⟩,
    ⟨389, true, ((mkRat (22933) 125000))⟩,
    ⟨37, true, ((mkRat (414529) 1000000))⟩,
    ⟨38, true, ((mkRat (605933) 1000000))⟩,
    ⟨347, true, ((mkRat (91021) 250000))⟩,
    ⟨348, true, ((mkRat (46183) 125000))⟩,
    ⟨467, true, ((mkRat (285993) 1000000))⟩,
    ⟨459, true, ((mkRat (1217) 10000))⟩,
    ⟨678, true, ((mkRat (23767) 200000))⟩,
    ⟨36, true, ((mkRat (3479) 15625))⟩,
    ⟨78, true, ((mkRat (60967) 200000))⟩,
    ⟨457, true, ((mkRat (3077) 10000))⟩,
    ⟨345, true, ((mkRat (4577) 12500))⟩,
    ⟨379, true, ((mkRat (44593) 250000))⟩,
    ⟨679, true, ((mkRat (100173) 1000000))⟩,
    ⟨46, true, ((mkRat (254377) 1000000))⟩,
    ⟨389, true, ((mkRat (91903) 500000))⟩,
    ⟨37, true, ((mkRat (415563) 1000000))⟩,
    ⟨38, true, ((mkRat (75801) 125000))⟩,
    ⟨347, true, ((mkRat (91093) 250000))⟩,
    ⟨348, true, ((mkRat (184903) 500000))⟩,
    ⟨467, true, ((mkRat (286173) 1000000))⟩,
    ⟨678, true, ((mkRat (29709) 250000))⟩,
    ⟨16, false, ((mkRat (597339) 1000000))⟩,
    ⟨78, true, ((mkRat (76209) 250000))⟩,
    ⟨379, true, ((mkRat (178479) 1000000))⟩,
    ⟨389, true, ((mkRat (3679) 20000))⟩,
    ⟨37, true, ((mkRat (415851) 1000000))⟩,
    ⟨38, true, ((mkRat (2427) 4000))⟩,
    ⟨347, true, ((mkRat (364479) 1000000))⟩,
    ⟨348, true, ((mkRat (7399) 20000))⟩,
    ⟨459, true, ((mkRat (121731) 1000000))⟩,
    ⟨457, true, ((mkRat (307731) 1000000))⟩,
    ⟨345, true, ((mkRat (91559) 250000))⟩,
    ⟨379, true, ((mkRat (178541) 1000000))⟩,
    ⟨679, true, ((mkRat (50121) 500000))⟩,
    ⟨46, true, ((mkRat (127193) 500000))⟩,
    ⟨389, true, ((mkRat (183993) 1000000))⟩,
    ⟨38, true, ((mkRat (303447) 500000))⟩,
    ⟨347, true, ((mkRat (364541) 1000000))⟩,
    ⟨348, true, ((mkRat (369993) 1000000))⟩,
    ⟨467, true, ((mkRat (143121) 500000))⟩,
    ⟨16, false, ((mkRat (597257) 1000000))⟩,
    ⟨379, true, ((mkRat (17857) 100000))⟩,
    ⟨37, true, ((mkRat (20801) 50000))⟩,
    ⟨38, true, ((mkRat (606937) 1000000))⟩,
    ⟨347, true, ((mkRat (36457) 100000))⟩,
    ⟨459, true, ((mkRat (24347) 200000))⟩,
    ⟨457, true, ((mkRat (61547) 200000))⟩,
    ⟨345, true, ((mkRat (293) 800))⟩,
    ⟨379, true, ((mkRat (8929) 50000))⟩,
    ⟨679, true, ((mkRat (50129) 500000))⟩,
    ⟨46, true, ((mkRat (63597) 250000))⟩,
    ⟨389, true, ((mkRat (92011) 500000))⟩,
    ⟨347, true, ((mkRat (18229) 50000))⟩,
    ⟨348, true, ((mkRat (185011) 500000))⟩,
    ⟨467, true, ((mkRat (143129) 500000))⟩,
    ⟨46, false, ((mkRat (117723) 250000))⟩]
theorem bittt_node_rmmpppppmpStage0Records_eq : bittt_node_rmmpppppmpStage0Records = bittt_node_rmmpppppmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpppppmpStage0Area0_checked :
    bittt_node_rmmpppppmpStage0.area.checkSlice .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Area1_checked :
    bittt_node_rmmpppppmpStage0.area.checkSlice .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Area2_checked :
    bittt_node_rmmpppppmpStage0.area.checkSlice .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Area3_checked :
    bittt_node_rmmpppppmpStage0.area.checkSlice .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Area4_checked :
    bittt_node_rmmpppppmpStage0.area.checkSlice .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Area5_checked :
    bittt_node_rmmpppppmpStage0.area.checkSlice .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Area6_checked :
    bittt_node_rmmpppppmpStage0.area.checkSlice .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Area7_checked :
    bittt_node_rmmpppppmpStage0.area.checkSlice .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Area8_checked :
    bittt_node_rmmpppppmpStage0.area.checkSlice .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Area9_checked :
    bittt_node_rmmpppppmpStage0.area.checkSlice .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Area10_checked :
    bittt_node_rmmpppppmpStage0.area.checkSlice .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Area11_checked :
    bittt_node_rmmpppppmpStage0.area.checkSlice .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Area12_checked :
    bittt_node_rmmpppppmpStage0.area.checkSlice .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Area13_checked :
    bittt_node_rmmpppppmpStage0.area.checkSlice .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Area_checked :
    bittt_node_rmmpppppmpStage0.area.check .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpppppmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12)] bittt_node_rmmpppppmpStage0Records_eq (by decide +kernel) bittt_node_rmmpppppmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppmpStage0Area0_checked, bittt_node_rmmpppppmpStage0Area1_checked, bittt_node_rmmpppppmpStage0Area2_checked, bittt_node_rmmpppppmpStage0Area3_checked, bittt_node_rmmpppppmpStage0Area4_checked, bittt_node_rmmpppppmpStage0Area5_checked, bittt_node_rmmpppppmpStage0Area6_checked, bittt_node_rmmpppppmpStage0Area7_checked, bittt_node_rmmpppppmpStage0Area8_checked, bittt_node_rmmpppppmpStage0Area9_checked, bittt_node_rmmpppppmpStage0Area10_checked, bittt_node_rmmpppppmpStage0Area11_checked, bittt_node_rmmpppppmpStage0Area12_checked, bittt_node_rmmpppppmpStage0Area13_checked]

theorem bittt_node_rmmpppppmpStage0Factors0_checked :
    (listSlice bittt_node_rmmpppppmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Factors1_checked :
    (listSlice bittt_node_rmmpppppmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Factors2_checked :
    (listSlice bittt_node_rmmpppppmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Factors3_checked :
    (listSlice bittt_node_rmmpppppmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Factors_checked : bittt_node_rmmpppppmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppmpStage0Factors0_checked, bittt_node_rmmpppppmpStage0Factors1_checked, bittt_node_rmmpppppmpStage0Factors2_checked, bittt_node_rmmpppppmpStage0Factors3_checked]

def bittt_node_rmmpppppmpStage0CutData1 : List Cut := (bittt_node_rmmpppppmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmpppppmpStage0CutBox1 : Box := [((mkRat (793509) 1000000), 1), ((mkRat (74921) 200000), (mkRat (909019) 1000000)), ((mkRat (25577) 250000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (4953) 12500)), ((mkRat (93) 1000), (mkRat (11337) 62500)), ((mkRat (93783) 200000), (mkRat (69137) 100000)), ((mkRat (4541) 15625), (mkRat (14733) 20000)), ((mkRat (310159) 1000000), (mkRat (153823) 250000)), ((mkRat (16877) 20000), 1), ((mkRat (5371) 10000), (mkRat (421927) 500000)), ((mkRat (347) 500), (mkRat (218649) 250000)), ((mkRat (188093) 250000), 1), ((mkRat (26487) 50000), (mkRat (165283) 200000)), ((mkRat (604283) 1000000), (mkRat (816711) 1000000))]
theorem bittt_node_rmmpppppmpStage0Cut1_checked : fastRefineBox (bittt_node_rmmpppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0CutData1 = some bittt_node_rmmpppppmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0CutData2 : List Cut := (bittt_node_rmmpppppmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmpppppmpStage0CutBox2 : Box := [((mkRat (793509) 1000000), (mkRat (198947) 200000)), ((mkRat (74921) 200000), (mkRat (454471) 500000)), ((mkRat (25577) 250000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (4953) 12500)), ((mkRat (23373) 250000), (mkRat (11337) 62500)), ((mkRat (93783) 200000), (mkRat (69137) 100000)), ((mkRat (4541) 15625), (mkRat (14733) 20000)), ((mkRat (310159) 1000000), (mkRat (153823) 250000)), ((mkRat (16877) 20000), 1), ((mkRat (303983) 500000), (mkRat (421927) 500000)), ((mkRat (347) 500), (mkRat (218649) 250000)), ((mkRat (15433) 20000), 1), ((mkRat (26487) 50000), (mkRat (165283) 200000)), ((mkRat (604283) 1000000), (mkRat (816711) 1000000))]
theorem bittt_node_rmmpppppmpStage0Cut2_checked : fastRefineBox (bittt_node_rmmpppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmpStage0CutBox1 bittt_node_rmmpppppmpStage0CutData2 = some bittt_node_rmmpppppmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0CutData3 : List Cut := (bittt_node_rmmpppppmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmpppppmpStage0CutBox3 : Box := [((mkRat (793509) 1000000), (mkRat (198947) 200000)), ((mkRat (74921) 200000), (mkRat (454471) 500000)), ((mkRat (25577) 250000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (4953) 12500)), ((mkRat (23373) 250000), (mkRat (11337) 62500)), ((mkRat (93783) 200000), (mkRat (69137) 100000)), ((mkRat (163731) 500000), (mkRat (14733) 20000)), ((mkRat (310159) 1000000), (mkRat (265781) 500000)), ((mkRat (16877) 20000), 1), ((mkRat (303983) 500000), (mkRat (421927) 500000)), ((mkRat (347) 500), (mkRat (218649) 250000)), ((mkRat (200833) 250000), 1), ((mkRat (529811) 1000000), (mkRat (759179) 1000000)), ((mkRat (604283) 1000000), (mkRat (816711) 1000000))]
theorem bittt_node_rmmpppppmpStage0Cut3_checked : fastRefineBox (bittt_node_rmmpppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmpStage0CutBox2 bittt_node_rmmpppppmpStage0CutData3 = some bittt_node_rmmpppppmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0CutData4 : List Cut := (bittt_node_rmmpppppmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmpppppmpStage0CutBox4 : Box := [((mkRat (793509) 1000000), (mkRat (198947) 200000)), ((mkRat (74921) 200000), (mkRat (454471) 500000)), ((mkRat (25577) 250000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (4953) 12500)), ((mkRat (23373) 250000), (mkRat (180949) 1000000)), ((mkRat (235327) 500000), (mkRat (69137) 100000)), ((mkRat (163731) 500000), (mkRat (14733) 20000)), ((mkRat (155701) 500000), (mkRat (265781) 500000)), ((mkRat (16877) 20000), 1), ((mkRat (303983) 500000), (mkRat (421927) 500000)), ((mkRat (347) 500), (mkRat (218649) 250000)), ((mkRat (200833) 250000), 1), ((mkRat (529811) 1000000), (mkRat (362441) 500000)), ((mkRat (604283) 1000000), (mkRat (163339) 200000))]
theorem bittt_node_rmmpppppmpStage0Cut4_checked : fastRefineBox (bittt_node_rmmpppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmpStage0CutBox3 bittt_node_rmmpppppmpStage0CutData4 = some bittt_node_rmmpppppmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0CutData5 : List Cut := (bittt_node_rmmpppppmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmpppppmpStage0CutBox5 : Box := [((mkRat (793509) 1000000), (mkRat (198947) 200000)), ((mkRat (74921) 200000), (mkRat (454471) 500000)), ((mkRat (25577) 250000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (4953) 12500)), ((mkRat (23373) 250000), (mkRat (180949) 1000000)), ((mkRat (235327) 500000), (mkRat (171721) 250000)), ((mkRat (341269) 1000000), (mkRat (681519) 1000000)), ((mkRat (155701) 500000), (mkRat (265781) 500000)), ((mkRat (16877) 20000), 1), ((mkRat (303983) 500000), (mkRat (421927) 500000)), ((mkRat (347) 500), (mkRat (218649) 250000)), ((mkRat (200833) 250000), 1), ((mkRat (529811) 1000000), (mkRat (362441) 500000)), ((mkRat (79917) 125000), (mkRat (163339) 200000))]
theorem bittt_node_rmmpppppmpStage0Cut5_checked : fastRefineBox (bittt_node_rmmpppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmpStage0CutBox4 bittt_node_rmmpppppmpStage0CutData5 = some bittt_node_rmmpppppmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0CutData6 : List Cut := (bittt_node_rmmpppppmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmpppppmpStage0CutBox6 : Box := [((mkRat (793509) 1000000), (mkRat (198947) 200000)), ((mkRat (74921) 200000), (mkRat (454471) 500000)), ((mkRat (25577) 250000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (15849) 40000)), ((mkRat (23373) 250000), (mkRat (180949) 1000000)), ((mkRat (235327) 500000), (mkRat (83511) 125000)), ((mkRat (341269) 1000000), (mkRat (681519) 1000000)), ((mkRat (155701) 500000), (mkRat (265781) 500000)), ((mkRat (86873) 100000), 1), ((mkRat (303983) 500000), (mkRat (421927) 500000)), ((mkRat (697673) 1000000), (mkRat (218649) 250000)), ((mkRat (200833) 250000), 1), ((mkRat (529811) 1000000), (mkRat (700033) 1000000)), ((mkRat (79917) 125000), (mkRat (163339) 200000))]
theorem bittt_node_rmmpppppmpStage0Cut6_checked : fastRefineBox (bittt_node_rmmpppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmpStage0CutBox5 bittt_node_rmmpppppmpStage0CutData6 = some bittt_node_rmmpppppmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0CutData7 : List Cut := (bittt_node_rmmpppppmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmpppppmpStage0CutBox7 : Box := [((mkRat (793509) 1000000), (mkRat (968487) 1000000)), ((mkRat (74921) 200000), (mkRat (898571) 1000000)), ((mkRat (25577) 250000), (mkRat (248261) 1000000)), ((mkRat (70119) 250000), (mkRat (15849) 40000)), ((mkRat (23373) 250000), (mkRat (180949) 1000000)), ((mkRat (235327) 500000), (mkRat (83511) 125000)), ((mkRat (341269) 1000000), (mkRat (681519) 1000000)), ((mkRat (155701) 500000), (mkRat (265781) 500000)), ((mkRat (86873) 100000), 1), ((mkRat (152251) 250000), (mkRat (421733) 500000)), ((mkRat (697673) 1000000), (mkRat (218649) 250000)), ((mkRat (200833) 250000), 1), ((mkRat (529811) 1000000), (mkRat (700033) 1000000)), ((mkRat (79917) 125000), (mkRat (163339) 200000))]
theorem bittt_node_rmmpppppmpStage0Cut7_checked : fastRefineBox (bittt_node_rmmpppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmpStage0CutBox6 bittt_node_rmmpppppmpStage0CutData7 = some bittt_node_rmmpppppmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0CutData8 : List Cut := (bittt_node_rmmpppppmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmpppppmpStage0CutBox8 : Box := [((mkRat (793509) 1000000), (mkRat (968487) 1000000)), ((mkRat (74921) 200000), (mkRat (898571) 1000000)), ((mkRat (25577) 250000), (mkRat (248261) 1000000)), ((mkRat (70119) 250000), (mkRat (15849) 40000)), ((mkRat (48013) 500000), (mkRat (180949) 1000000)), ((mkRat (235327) 500000), (mkRat (83511) 125000)), ((mkRat (341269) 1000000), (mkRat (681519) 1000000)), ((mkRat (155701) 500000), (mkRat (265199) 500000)), ((mkRat (86873) 100000), 1), ((mkRat (152251) 250000), (mkRat (421733) 500000)), ((mkRat (697673) 1000000), (mkRat (218649) 250000)), ((mkRat (407443) 500000), 1), ((mkRat (265499) 500000), (mkRat (700033) 1000000)), ((mkRat (79917) 125000), (mkRat (816247) 1000000))]
theorem bittt_node_rmmpppppmpStage0Cut8_checked : fastRefineBox (bittt_node_rmmpppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmpStage0CutBox7 bittt_node_rmmpppppmpStage0CutData8 = some bittt_node_rmmpppppmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0CutData9 : List Cut := (bittt_node_rmmpppppmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmpppppmpStage0CutBox9 : Box := [((mkRat (793509) 1000000), (mkRat (968487) 1000000)), ((mkRat (74921) 200000), (mkRat (898571) 1000000)), ((mkRat (25577) 250000), (mkRat (248261) 1000000)), ((mkRat (56587) 200000), (mkRat (15849) 40000)), ((mkRat (48013) 500000), (mkRat (85857) 500000)), ((mkRat (477067) 1000000), (mkRat (83511) 125000)), ((mkRat (349159) 1000000), (mkRat (681519) 1000000)), ((mkRat (334959) 1000000), (mkRat (265199) 500000)), ((mkRat (86873) 100000), 1), ((mkRat (152251) 250000), (mkRat (421733) 500000)), ((mkRat (697673) 1000000), (mkRat (218649) 250000)), ((mkRat (407443) 500000), 1), ((mkRat (265499) 500000), (mkRat (700033) 1000000)), ((mkRat (79917) 125000), (mkRat (816247) 1000000))]
theorem bittt_node_rmmpppppmpStage0Cut9_checked : fastRefineBox (bittt_node_rmmpppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmpStage0CutBox8 bittt_node_rmmpppppmpStage0CutData9 = some bittt_node_rmmpppppmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0CutData10 : List Cut := (bittt_node_rmmpppppmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmpppppmpStage0CutBox10 : Box := [((mkRat (793509) 1000000), (mkRat (968487) 1000000)), ((mkRat (74921) 200000), (mkRat (898571) 1000000)), ((mkRat (25577) 250000), (mkRat (30517) 125000)), ((mkRat (56587) 200000), (mkRat (15849) 40000)), ((mkRat (48013) 500000), (mkRat (85857) 500000)), ((mkRat (477067) 1000000), (mkRat (83511) 125000)), ((mkRat (349159) 1000000), (mkRat (681049) 1000000)), ((mkRat (334959) 1000000), (mkRat (265199) 500000)), ((mkRat (879541) 1000000), 1), ((mkRat (152251) 250000), (mkRat (421733) 500000)), ((mkRat (697673) 1000000), (mkRat (218649) 250000)), ((mkRat (407443) 500000), 1), ((mkRat (265499) 500000), (mkRat (682307) 1000000)), ((mkRat (643431) 1000000), (mkRat (816247) 1000000))]
theorem bittt_node_rmmpppppmpStage0Cut10_checked : fastRefineBox (bittt_node_rmmpppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmpStage0CutBox9 bittt_node_rmmpppppmpStage0CutData10 = some bittt_node_rmmpppppmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0CutData11 : List Cut := (bittt_node_rmmpppppmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmpppppmpStage0CutBox11 : Box := [((mkRat (793509) 1000000), (mkRat (968487) 1000000)), ((mkRat (76187) 200000), (mkRat (898571) 1000000)), ((mkRat (103497) 1000000), (mkRat (30517) 125000)), ((mkRat (144039) 500000), (mkRat (15849) 40000)), ((mkRat (48013) 500000), (mkRat (85857) 500000)), ((mkRat (477067) 1000000), (mkRat (658917) 1000000)), ((mkRat (349159) 1000000), (mkRat (681049) 1000000)), ((mkRat (334959) 1000000), (mkRat (265199) 500000)), ((mkRat (879541) 1000000), 1), ((mkRat (152251) 250000), (mkRat (421733) 500000)), ((mkRat (716581) 1000000), (mkRat (218649) 250000)), ((mkRat (407443) 500000), 1), ((mkRat (265499) 500000), (mkRat (682307) 1000000)), ((mkRat (643431) 1000000), (mkRat (816247) 1000000))]
theorem bittt_node_rmmpppppmpStage0Cut11_checked : fastRefineBox (bittt_node_rmmpppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmpStage0CutBox10 bittt_node_rmmpppppmpStage0CutData11 = some bittt_node_rmmpppppmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0CutData12 : List Cut := (bittt_node_rmmpppppmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmpppppmpStage0CutBox12 : Box := [((mkRat (793509) 1000000), (mkRat (958893) 1000000)), ((mkRat (76187) 200000), (mkRat (111737) 125000)), ((mkRat (103497) 1000000), (mkRat (30517) 125000)), ((mkRat (144039) 500000), (mkRat (15849) 40000)), ((mkRat (48013) 500000), (mkRat (85857) 500000)), ((mkRat (477067) 1000000), (mkRat (658917) 1000000)), ((mkRat (349159) 1000000), (mkRat (681049) 1000000)), ((mkRat (334959) 1000000), (mkRat (265199) 500000)), ((mkRat (879541) 1000000), 1), ((mkRat (615603) 1000000), (mkRat (841363) 1000000)), ((mkRat (716581) 1000000), (mkRat (10929) 12500)), ((mkRat (407443) 500000), 1), ((mkRat (265499) 500000), (mkRat (682307) 1000000)), ((mkRat (643431) 1000000), (mkRat (816247) 1000000))]
theorem bittt_node_rmmpppppmpStage0Cut12_checked : fastRefineBox (bittt_node_rmmpppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmpStage0CutBox11 bittt_node_rmmpppppmpStage0CutData12 = some bittt_node_rmmpppppmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0CutData13 : List Cut := (bittt_node_rmmpppppmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmpppppmpStage0CutBox13 : Box := [((mkRat (793509) 1000000), (mkRat (958893) 1000000)), ((mkRat (386029) 1000000), (mkRat (111737) 125000)), ((mkRat (103497) 1000000), (mkRat (30517) 125000)), ((mkRat (144039) 500000), (mkRat (15849) 40000)), ((mkRat (48493) 500000), (mkRat (85857) 500000)), ((mkRat (477067) 1000000), (mkRat (658917) 1000000)), ((mkRat (349159) 1000000), (mkRat (681049) 1000000)), ((mkRat (334959) 1000000), (mkRat (65511) 125000)), ((mkRat (879541) 1000000), 1), ((mkRat (615603) 1000000), (mkRat (841363) 1000000)), ((mkRat (716581) 1000000), (mkRat (10929) 12500)), ((mkRat (821353) 1000000), 1), ((mkRat (268867) 500000), (mkRat (682307) 1000000)), ((mkRat (643431) 1000000), (mkRat (816247) 1000000))]
theorem bittt_node_rmmpppppmpStage0Cut13_checked : fastRefineBox (bittt_node_rmmpppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmpStage0CutBox12 bittt_node_rmmpppppmpStage0CutData13 = some bittt_node_rmmpppppmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0CutData14 : List Cut := (bittt_node_rmmpppppmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmmpppppmpStage0CutBox14 : Box := [((mkRat (793509) 1000000), (mkRat (958893) 1000000)), ((mkRat (386029) 1000000), (mkRat (111737) 125000)), ((mkRat (103497) 1000000), (mkRat (30517) 125000)), ((mkRat (28833) 100000), (mkRat (15849) 40000)), ((mkRat (48493) 500000), (mkRat (2101) 12500)), ((mkRat (47949) 100000), (mkRat (658917) 1000000)), ((mkRat (349159) 1000000), (mkRat (681049) 1000000)), ((mkRat (338433) 1000000), (mkRat (65511) 125000)), ((mkRat (879541) 1000000), 1), ((mkRat (615603) 1000000), (mkRat (841363) 1000000)), ((mkRat (716581) 1000000), (mkRat (10929) 12500)), ((mkRat (821353) 1000000), 1), ((mkRat (268867) 500000), (mkRat (682307) 1000000)), ((mkRat (643431) 1000000), (mkRat (406869) 500000))]
theorem bittt_node_rmmpppppmpStage0Cut14_checked : fastRefineBox (bittt_node_rmmpppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmpStage0CutBox13 bittt_node_rmmpppppmpStage0CutData14 = some bittt_node_rmmpppppmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0CutData15 : List Cut := (bittt_node_rmmpppppmpStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmmpppppmpStage0CutBox15 : Box := [((mkRat (793509) 1000000), (mkRat (958893) 1000000)), ((mkRat (386029) 1000000), (mkRat (111737) 125000)), ((mkRat (103497) 1000000), (mkRat (119203) 500000)), ((mkRat (28833) 100000), (mkRat (15849) 40000)), ((mkRat (48493) 500000), (mkRat (2101) 12500)), ((mkRat (47949) 100000), (mkRat (658917) 1000000)), ((mkRat (10999) 31250), (mkRat (678549) 1000000)), ((mkRat (338433) 1000000), (mkRat (65511) 125000)), ((mkRat (879541) 1000000), 1), ((mkRat (615603) 1000000), (mkRat (841363) 1000000)), ((mkRat (716581) 1000000), (mkRat (10929) 12500)), ((mkRat (821353) 1000000), 1), ((mkRat (268867) 500000), (mkRat (135731) 200000)), ((mkRat (648913) 1000000), (mkRat (406869) 500000))]
theorem bittt_node_rmmpppppmpStage0Cut15_checked : fastRefineBox (bittt_node_rmmpppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmpStage0CutBox14 bittt_node_rmmpppppmpStage0CutData15 = some bittt_node_rmmpppppmpStage0CutBox15 := by
  decide +kernel

def bittt_node_rmmpppppmpStage0CutData16 : List Cut := (bittt_node_rmmpppppmpStage0.coordinate.updates.drop 75).take 4
def bittt_node_rmmpppppmpStage0CutBox16 : Box := [((mkRat (793509) 1000000), (mkRat (958893) 1000000)), ((mkRat (386029) 1000000), (mkRat (111737) 125000)), ((mkRat (103497) 1000000), (mkRat (119203) 500000)), ((mkRat (28833) 100000), (mkRat (15817) 40000)), ((mkRat (48493) 500000), (mkRat (2101) 12500)), ((mkRat (47949) 100000), (mkRat (163363) 250000)), ((mkRat (10999) 31250), (mkRat (678549) 1000000)), ((mkRat (338433) 1000000), (mkRat (65511) 125000)), ((mkRat (110779) 125000), 1), ((mkRat (615603) 1000000), (mkRat (832251) 1000000)), ((mkRat (716581) 1000000), (mkRat (10929) 12500)), ((mkRat (821353) 1000000), 1), ((mkRat (268867) 500000), (mkRat (135731) 200000)), ((mkRat (648913) 1000000), (mkRat (406869) 500000))]
theorem bittt_node_rmmpppppmpStage0Cut16_checked : fastRefineBox (bittt_node_rmmpppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmpStage0CutBox15 bittt_node_rmmpppppmpStage0CutData16 = some bittt_node_rmmpppppmpStage0CutBox16 := by
  decide +kernel

theorem bittt_node_rmmpppppmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmpppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0.coordinate.updates = some bittt_node_rmmpppppmpStage0.coordinate.final := by
  let chunks := bittt_node_rmmpppppmpStage0CutData1 ++ (bittt_node_rmmpppppmpStage0CutData2 ++ (bittt_node_rmmpppppmpStage0CutData3 ++ (bittt_node_rmmpppppmpStage0CutData4 ++ (bittt_node_rmmpppppmpStage0CutData5 ++ (bittt_node_rmmpppppmpStage0CutData6 ++ (bittt_node_rmmpppppmpStage0CutData7 ++ (bittt_node_rmmpppppmpStage0CutData8 ++ (bittt_node_rmmpppppmpStage0CutData9 ++ (bittt_node_rmmpppppmpStage0CutData10 ++ (bittt_node_rmmpppppmpStage0CutData11 ++ (bittt_node_rmmpppppmpStage0CutData12 ++ (bittt_node_rmmpppppmpStage0CutData13 ++ (bittt_node_rmmpppppmpStage0CutData14 ++ (bittt_node_rmmpppppmpStage0CutData15 ++ (bittt_node_rmmpppppmpStage0CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rmmpppppmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmpppppmpStage0CutBox16 = bittt_node_rmmpppppmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmpppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmpStage0Input updates = some bittt_node_rmmpppppmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmpppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmpppppmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmpppppmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmpppppmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmpppppmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmpppppmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmpppppmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmpppppmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmpppppmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmpppppmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmpppppmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmpppppmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmpppppmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmpppppmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rmmpppppmpStage0Cut14_checked (fastRefineBox_compose bittt_node_rmmpppppmpStage0Cut15_checked (bittt_node_rmmpppppmpStage0Cut16_checked)))))))))))))))))

theorem bittt_node_rmmpppppmpStage0Coordinate_checked :
    bittt_node_rmmpppppmpStage0.coordinate.check .bittt bittt_node_rmmpppppmpStage0Input bittt_node_rmmpppppmpStage0Facts6 bittt_node_rmmpppppmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmpppppmpStage0Factors_checked bittt_node_rmmpppppmpStage0Cuts_checked

theorem bittt_node_rmmpppppmpStage0_checked : bittt_node_rmmpppppmpStage0.check .bittt bittt_node_rmmpppppmpStage0Input (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmpppppmpStage0Signs_checked bittt_node_rmmpppppmpStage0Area_checked (bittt_node_rmmpppppmpStage0Records_eq ▸ bittt_node_rmmpppppmpStage0Coordinate_checked)

def bittt_node_rmmpppppmpEndInput : Box := [((mkRat (793509) 1000000), (mkRat (958893) 1000000)), ((mkRat (386029) 1000000), (mkRat (111737) 125000)), ((mkRat (103497) 1000000), (mkRat (119203) 500000)), ((mkRat (28833) 100000), (mkRat (15817) 40000)), ((mkRat (48493) 500000), (mkRat (2101) 12500)), ((mkRat (47949) 100000), (mkRat (163363) 250000)), ((mkRat (10999) 31250), (mkRat (678549) 1000000)), ((mkRat (338433) 1000000), (mkRat (65511) 125000)), ((mkRat (110779) 125000), 1), ((mkRat (615603) 1000000), (mkRat (832251) 1000000)), ((mkRat (716581) 1000000), (mkRat (10929) 12500)), ((mkRat (821353) 1000000), 1), ((mkRat (268867) 500000), (mkRat (135731) 200000)), ((mkRat (648913) 1000000), (mkRat (406869) 500000))]

def bittt_node_rmmpppppmpEndFacts0 : List SFact := (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmmpppppmpEndSignData1 : List SignStep := (bittt_node_rmmpppppmpEnd.signs.drop 0).take 8
def bittt_node_rmmpppppmpEndFacts1 : List SFact := bittt_node_rmmpppppmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmpEndFacts0
theorem bittt_node_rmmpppppmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts0 bittt_node_rmmpppppmpEndSignData1 = some bittt_node_rmmpppppmpEndFacts1 := by
  decide +kernel

def bittt_node_rmmpppppmpEndSignData2 : List SignStep := (bittt_node_rmmpppppmpEnd.signs.drop 8).take 8
def bittt_node_rmmpppppmpEndFacts2 : List SFact := bittt_node_rmmpppppmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmpEndFacts1
theorem bittt_node_rmmpppppmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts1 bittt_node_rmmpppppmpEndSignData2 = some bittt_node_rmmpppppmpEndFacts2 := by
  decide +kernel

def bittt_node_rmmpppppmpEndSignData3 : List SignStep := (bittt_node_rmmpppppmpEnd.signs.drop 16).take 8
def bittt_node_rmmpppppmpEndFacts3 : List SFact := bittt_node_rmmpppppmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmpEndFacts2
theorem bittt_node_rmmpppppmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts2 bittt_node_rmmpppppmpEndSignData3 = some bittt_node_rmmpppppmpEndFacts3 := by
  decide +kernel

def bittt_node_rmmpppppmpEndSignData4 : List SignStep := (bittt_node_rmmpppppmpEnd.signs.drop 24).take 8
def bittt_node_rmmpppppmpEndFacts4 : List SFact := bittt_node_rmmpppppmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmpEndFacts3
theorem bittt_node_rmmpppppmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts3 bittt_node_rmmpppppmpEndSignData4 = some bittt_node_rmmpppppmpEndFacts4 := by
  decide +kernel

def bittt_node_rmmpppppmpEndSignData5 : List SignStep := (bittt_node_rmmpppppmpEnd.signs.drop 32).take 8
def bittt_node_rmmpppppmpEndFacts5 : List SFact := bittt_node_rmmpppppmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmpEndFacts4
theorem bittt_node_rmmpppppmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts4 bittt_node_rmmpppppmpEndSignData5 = some bittt_node_rmmpppppmpEndFacts5 := by
  decide +kernel

def bittt_node_rmmpppppmpEndSignData6 : List SignStep := (bittt_node_rmmpppppmpEnd.signs.drop 40).take 5
def bittt_node_rmmpppppmpEndFacts6 : List SFact := bittt_node_rmmpppppmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmpEndFacts5
theorem bittt_node_rmmpppppmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts5 bittt_node_rmmpppppmpEndSignData6 = some bittt_node_rmmpppppmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rmmpppppmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts0 bittt_node_rmmpppppmpEnd.signs = some bittt_node_rmmpppppmpEndFacts6 := by
  let chunks := bittt_node_rmmpppppmpEndSignData1 ++ (bittt_node_rmmpppppmpEndSignData2 ++ (bittt_node_rmmpppppmpEndSignData3 ++ (bittt_node_rmmpppppmpEndSignData4 ++ (bittt_node_rmmpppppmpEndSignData5 ++ (bittt_node_rmmpppppmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rmmpppppmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts0 steps = some bittt_node_rmmpppppmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmmpppppmpEndSigns1_checked (replaySigns_compose bittt_node_rmmpppppmpEndSigns2_checked (replaySigns_compose bittt_node_rmmpppppmpEndSigns3_checked (replaySigns_compose bittt_node_rmmpppppmpEndSigns4_checked (replaySigns_compose bittt_node_rmmpppppmpEndSigns5_checked (bittt_node_rmmpppppmpEndSigns6_checked))))))

theorem bittt_node_rmmpppppmpEndSeeds0_checked :
    (listSlice bittt_node_rmmpppppmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpEndSeeds1_checked :
    (listSlice bittt_node_rmmpppppmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpEndSeeds2_checked :
    (listSlice bittt_node_rmmpppppmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpEndSeeds3_checked :
    (listSlice bittt_node_rmmpppppmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpEndSeeds4_checked :
    (listSlice bittt_node_rmmpppppmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpEndSeeds5_checked :
    (listSlice bittt_node_rmmpppppmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpEndSeeds6_checked :
    (listSlice bittt_node_rmmpppppmpEnd.area.seeds (48,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpEndSeeds_checked : bittt_node_rmmpppppmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppmpEndSeeds0_checked, bittt_node_rmmpppppmpEndSeeds1_checked, bittt_node_rmmpppppmpEndSeeds2_checked, bittt_node_rmmpppppmpEndSeeds3_checked, bittt_node_rmmpppppmpEndSeeds4_checked, bittt_node_rmmpppppmpEndSeeds5_checked, bittt_node_rmmpppppmpEndSeeds6_checked]

def bittt_node_rmmpppppmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (793509) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (823) 1000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (213348384303) 500000000000))⟩,
    ⟨34, true, ((mkRat (18114566149) 20000000000))⟩,
    ⟨35, true, ((mkRat (2746366997) 6250000000))⟩,
    ⟨37, true, ((mkRat (377197) 1000000))⟩,
    ⟨38, true, ((mkRat (3830686663) 6250000000))⟩,
    ⟨39, true, ((mkRat (48711757607) 100000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (4319233027) 20000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (15166810581) 40000000000))⟩,
    ⟨15, false, ((mkRat (2014634193) 12500000000))⟩,
    ⟨17, false, ((mkRat (958893) 1000000))⟩,
    ⟨47, false, ((mkRat (82250318701) 100000000000))⟩,
    ⟨48, false, ((mkRat (63749928951) 100000000000))⟩,
    ⟨137, false, ((mkRat (364377) 500000))⟩,
    ⟨347, false, ((mkRat (25931617959) 50000000000))⟩,
    ⟨348, false, ((mkRat (52534179297) 100000000000))⟩,
    ⟨357, false, ((mkRat (164518766139) 250000000000))⟩,
    ⟨358, false, ((mkRat (381149979901) 500000000000))⟩,
    ⟨457, false, ((mkRat (110995852817) 250000000000))⟩,
    ⟨19, false, ((mkRat (586893) 1000000))⟩,
    ⟨79, false, ((mkRat (439197) 1000000))⟩,
    ⟨46, false, ((mkRat (56313) 125000))⟩,
    ⟨49, false, ((mkRat (56313) 125000))⟩,
    ⟨48, true, ((mkRat (401961) 1000000))⟩,
    ⟨379, false, ((mkRat (332633) 1000000))⟩,
    ⟨57, true, ((mkRat (186039) 500000))⟩,
    ⟨134, true, ((mkRat (254233) 1000000))⟩,
    ⟨147, true, ((mkRat (141943) 1000000))⟩,
    ⟨347, true, ((mkRat (1032) 3125))⟩,
    ⟨56, true, ((mkRat (114681) 1000000))⟩,
    ⟨678, true, ((mkRat (11519) 100000))⟩,
    ⟨137, true, ((mkRat (197767) 500000))⟩,
    ⟨479, true, ((mkRat (1697) 15625))⟩,
    ⟨178, true, ((mkRat (141943) 1000000))⟩,
    ⟨379, true, ((mkRat (17503) 100000))⟩,
    ⟨347, true, ((mkRat (360463) 1000000))⟩,
    ⟨379, true, ((mkRat (39541) 200000))⟩,
    ⟨345, true, ((mkRat (366939) 1000000))⟩,
    ⟨49, true, ((mkRat (31549) 100000))⟩,
    ⟨137, true, ((mkRat (510349) 1000000))⟩,
    ⟨389, true, ((mkRat (22631) 125000))⟩,
    ⟨459, true, ((mkRat (136773) 1000000))⟩,
    ⟨19, true, ((mkRat (446757) 1000000))⟩,
    ⟨347, true, ((mkRat (78959) 200000))⟩,
    ⟨79, true, ((mkRat (279619) 1000000))⟩,
    ⟨159, true, ((mkRat (20177) 125000))⟩,
    ⟨679, true, ((mkRat (13343) 125000))⟩,
    ⟨69, true, ((mkRat (6187) 62500))⟩,
    ⟨139, true, ((mkRat (251539) 1000000))⟩,
    ⟨489, true, ((mkRat (109433) 1000000))⟩,
    ⟨169, true, ((mkRat (4887) 31250))⟩,
    ⟨135, true, ((mkRat (139007) 1000000))⟩,
    ⟨145, true, ((mkRat (12721) 125000))⟩,
    ⟨389, true, ((mkRat (39447) 200000))⟩,
    ⟨14, true, ((mkRat (35971) 125000))⟩,
    ⟨16, true, ((mkRat (300681) 1000000))⟩,
    ⟨37, true, ((mkRat (23901) 50000))⟩,
    ⟨47, true, ((mkRat (703717) 1000000))⟩,
    ⟨48, true, ((mkRat (517923) 1000000))⟩,
    ⟨79, true, ((mkRat (18671) 62500))⟩,
    ⟨137, true, ((mkRat (135561) 250000))⟩,
    ⟨157, true, ((mkRat (43427) 125000))⟩,
    ⟨167, true, ((mkRat (11129) 31250))⟩,
    ⟨347, true, ((mkRat (399313) 1000000))⟩,
    ⟨457, true, ((mkRat (338381) 1000000))⟩,
    ⟨57, true, ((mkRat (374461) 1000000))⟩,
    ⟨357, true, ((mkRat (227747) 500000))⟩,
    ⟨145, true, ((mkRat (118027) 1000000))⟩,
    ⟨46, false, ((mkRat (102337) 250000))⟩,
    ⟨19, false, ((mkRat (567157) 1000000))⟩,
    ⟨49, false, ((mkRat (79367) 200000))⟩,
    ⟨479, true, ((mkRat (14059) 125000))⟩,
    ⟨489, true, ((mkRat (134211) 1000000))⟩,
    ⟨459, true, ((mkRat (14251) 100000))⟩,
    ⟨379, true, ((mkRat (109371) 500000))⟩,
    ⟨19, true, ((mkRat (24671) 50000))⟩,
    ⟨59, true, ((mkRat (54649) 250000))⟩,
    ⟨159, true, ((mkRat (16371) 100000))⟩,
    ⟨49, true, ((mkRat (80769) 250000))⟩,
    ⟨39, true, ((mkRat (109897) 200000))⟩,
    ⟨14, true, ((mkRat (304027) 1000000))⟩,
    ⟨17, true, ((mkRat (221289) 250000))⟩,
    ⟨47, true, ((mkRat (183571) 250000))⟩,
    ⟨48, true, ((mkRat (550287) 1000000))⟩,
    ⟨137, true, ((mkRat (563281) 1000000))⟩,
    ⟨157, true, ((mkRat (34971) 100000))⟩,
    ⟨348, true, ((mkRat (212223) 500000))⟩,
    ⟨467, true, ((mkRat (39027) 125000))⟩,
    ⟨468, true, ((mkRat (320211) 1000000))⟩,
    ⟨134, true, ((mkRat (6691) 20000))⟩,
    ⟨147, true, ((mkRat (151471) 1000000))⟩,
    ⟨346, true, ((mkRat (11761) 100000))⟩,
    ⟨49, true, ((mkRat (65761) 200000))⟩,
    ⟨678, true, ((mkRat (143681) 1000000))⟩,
    ⟨479, true, ((mkRat (23681) 200000))⟩,
    ⟨379, true, ((mkRat (233961) 1000000))⟩,
    ⟨359, true, ((mkRat (38869) 125000))⟩,
    ⟨345, true, ((mkRat (113591) 250000))⟩,
    ⟨347, true, ((mkRat (469877) 1000000))⟩,
    ⟨159, true, ((mkRat (8167) 40000))⟩,
    ⟨679, true, ((mkRat (32359) 250000))⟩,
    ⟨69, true, ((mkRat (10289) 100000))⟩,
    ⟨19, true, ((mkRat (515771) 1000000))⟩,
    ⟨79, true, ((mkRat (162663) 500000))⟩,
    ⟨349, false, ((mkRat (91027) 1000000))⟩]
theorem bittt_node_rmmpppppmpEndRecords_eq : bittt_node_rmmpppppmpEndRecords = bittt_node_rmmpppppmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpppppmpEndArea0_checked :
    bittt_node_rmmpppppmpEnd.area.checkSlice .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts6 bittt_node_rmmpppppmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpEndArea1_checked :
    bittt_node_rmmpppppmpEnd.area.checkSlice .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts6 bittt_node_rmmpppppmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpEndArea2_checked :
    bittt_node_rmmpppppmpEnd.area.checkSlice .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts6 bittt_node_rmmpppppmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpEndArea3_checked :
    bittt_node_rmmpppppmpEnd.area.checkSlice .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts6 bittt_node_rmmpppppmpEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpEndArea4_checked :
    bittt_node_rmmpppppmpEnd.area.checkSlice .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts6 bittt_node_rmmpppppmpEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpEndArea5_checked :
    bittt_node_rmmpppppmpEnd.area.checkSlice .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts6 bittt_node_rmmpppppmpEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpEndArea6_checked :
    bittt_node_rmmpppppmpEnd.area.checkSlice .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts6 bittt_node_rmmpppppmpEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpEndArea7_checked :
    bittt_node_rmmpppppmpEnd.area.checkSlice .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts6 bittt_node_rmmpppppmpEndRecords (84,2) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmpEndArea_checked :
    bittt_node_rmmpppppmpEnd.area.check .bittt bittt_node_rmmpppppmpEndInput bittt_node_rmmpppppmpEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpppppmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 2)] bittt_node_rmmpppppmpEndRecords_eq (by decide +kernel) bittt_node_rmmpppppmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppmpEndArea0_checked, bittt_node_rmmpppppmpEndArea1_checked, bittt_node_rmmpppppmpEndArea2_checked, bittt_node_rmmpppppmpEndArea3_checked, bittt_node_rmmpppppmpEndArea4_checked, bittt_node_rmmpppppmpEndArea5_checked, bittt_node_rmmpppppmpEndArea6_checked, bittt_node_rmmpppppmpEndArea7_checked]

theorem bittt_node_rmmpppppmpEnd_checked : bittt_node_rmmpppppmpEnd.check .bittt bittt_node_rmmpppppmpEndInput (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmpppppmpEndSigns_checked bittt_node_rmmpppppmpEndArea_checked
  rw [← bittt_node_rmmpppppmpEndRecords_eq]
  decide +kernel

def bittt_node_rmmpppppmp : Branch :=
  .refine bittt_node_rmmpppppmpStage0 (.area bittt_node_rmmpppppmpEnd)

theorem bittt_node_rmmpppppmp_checked : bittt_node_rmmpppppmp.check .bittt [((mkRat (703373) 1000000), 1), ((mkRat (74921) 200000), (mkRat (909019) 1000000)), ((mkRat (51143) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (4953) 12500)), ((mkRat (93) 1000), (mkRat (11337) 62500)), ((mkRat (93783) 200000), (mkRat (69137) 100000)), ((mkRat (4541) 15625), (mkRat (14733) 20000)), ((mkRat (310159) 1000000), (mkRat (153823) 250000)), ((mkRat (210919) 250000), 1), ((mkRat (5371) 10000), (mkRat (421927) 500000)), ((mkRat (589789) 1000000), (mkRat (218649) 250000)), ((mkRat (188093) 250000), 1), ((mkRat (26487) 50000), (mkRat (165283) 200000)), ((mkRat (604283) 1000000), (mkRat (816711) 1000000))] (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  change bittt_node_rmmpppppmpStage0.check .bittt bittt_node_rmmpppppmpStage0Input (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) && (bittt_node_rmmpppppmpEnd.check .bittt bittt_node_rmmpppppmpEndInput (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true
  rw [bittt_node_rmmpppppmpStage0_checked, bittt_node_rmmpppppmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
