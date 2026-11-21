module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rpmpmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 2, ((2, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .capacity ⟨(2, 3, 8), [6], 9, ((2, 8, 9), true)⟩ true ((mkRat (37029505677) 62500000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true),
    .plucker ⟨2, 0, 6, 7, 9⟩ ((2, 6, 9), true),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), true)],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (40867815951) 250000000000))),
    (.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.floor (0, 1, 7) false, ((mkRat (318872542563) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (99587) 250000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 9) true, ((mkRat (21086650967) 125000000000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.floor (0, 4, 8) false, ((mkRat (259889) 1000000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 2, 3) true .box, ((mkRat (208274374561) 1000000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (892231) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66521404349) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (26360338397) 40000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (101789) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (167978097987) 200000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (138389949973) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33609508979) 50000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (82358502983) 250000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (37029505677) 62500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (11500019431) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [25, 6, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (354693) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [42, 26, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (803983) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [44, 30, 8], ⟨areaIndex (0, 6, 8), false, ((mkRat (30533) 40000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [50, 19, 26], ⟨areaIndex (2, 4, 6), false, ((mkRat (486191) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 6), [51, 23, 29], ⟨areaIndex (2, 3, 6), false, ((mkRat (28687) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 6), [51, 19, 23], ⟨areaIndex (3, 6, 7), false, ((mkRat (28687) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [20, 55, 24, 3, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (90813) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [20, 1, 14, 3, 43], ⟨areaIndex (1, 2, 3), true, ((mkRat (131951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [26, 1, 13, 7, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (191569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 7, 27, 3, 43], ⟨areaIndex (2, 3, 4), true, ((mkRat (51279) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 6, 7⟩), [20, 63, 29, 3, 43], ⟨areaIndex (2, 3, 6), true, ((mkRat (23337) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 6, 7⟩), [20, 63, 29, 3, 59], ⟨areaIndex (0, 3, 7), true, ((mkRat (216463) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 6, 9⟩), [21, 63, 31, 3, 59], ⟨areaIndex (0, 3, 9), true, ((mkRat (216463) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [28, 66, 32, 7, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (13751) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 6, 9⟩), [21, 13, 31, 62, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (70401) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [20, 15, 32, 62, 47], ⟨areaIndex (2, 3, 8), true, ((mkRat (107167) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [20, 15, 32, 62, 52], ⟨areaIndex (1, 3, 7), true, ((mkRat (184117) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 8⟩), [28, 13, 26, 15, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (13731) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 6, 7, 8⟩), [52, 60, 65, 32, 20], ⟨areaIndex (3, 6, 8), false, ((mkRat (132849) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [64, 10, 68, 4, 42], ⟨areaIndex (2, 4, 7), true, ((mkRat (26191) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [68, 11, 35, 7, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (165243) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 3, 7⟩), [23, 63, 29, 5, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (46127) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [26, 17, 34, 13, 73], ⟨areaIndex (1, 4, 6), true, ((mkRat (195311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [20, 35, 74, 32, 53], ⟨areaIndex (2, 7, 8), true, ((mkRat (253941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [32, 16, 35, 15, 54], ⟨areaIndex (1, 7, 8), true, ((mkRat (313109) 1000000))⟩⟩,
    ⟨.relation (.six 0 2 1 3 4 6), [26, 0, 77, 3, 13, 4, 46], ⟨areaIndex (0, 2, 6), true, ((mkRat (106847) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 8), [58, 44, 34, 3, 22, 63, 7], ⟨areaIndex (2, 6, 8), false, ((mkRat (403501) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 2 3 6 7), [65, 10, 29, 4, 23, 7, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (302921) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [35, 63, 32, 82, 75, 76, 57], ⟨areaIndex (3, 4, 7), true, ((mkRat (55929) 250000))⟩⟩,
    ⟨.relation (.six 1 3 2 7 8 9), [78, 69, 39, 62, 25, 71, 48], ⟨areaIndex (2, 7, 9), true, ((mkRat (22053) 125000))⟩⟩,
    ⟨.relation (.six 1 8 3 4 7 9), [83, 18, 36, 15, 33, 16, 49], ⟨areaIndex (3, 4, 9), true, ((mkRat (135843) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 7), [1, 23, 71, 80, 2, 65, 43], ⟨areaIndex (1, 2, 6), true, ((mkRat (53891) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [7, 23, 83, 80, 10, 65, 43], ⟨areaIndex (2, 4, 6), true, ((mkRat (175171) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 7 8), [32, 86, 79, 65, 15, 23, 47], ⟨areaIndex (2, 6, 8), true, ((mkRat (237991) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 3 4 7 8), [35, 65, 32, 87, 75, 23, 81], ⟨areaIndex (3, 4, 7), true, ((mkRat (297) 1250))⟩⟩,
    ⟨.relation (.six 2 7 0 3 6 9), [63, 84, 31, 61, 67, 23, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (276081) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [55, 85, 25, 7, 12, 64, 54], ⟨areaIndex (0, 2, 9), true, ((mkRat (71187) 250000))⟩⟩,
    ⟨.relation (.six 3 7 0 2 8 9), [25, 66, 12, 20, 91, 32, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (51943) 500000))⟩⟩,
    ⟨.relation (.six 4 6 2 3 7 8), [20, 34, 32, 87, 78, 26, 52], ⟨areaIndex (4, 6, 7), true, ((mkRat (226237) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [3, 93, 7, 23, 4, 29, 50], ⟨areaIndex (0, 6, 7), true, ((mkRat (217449) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 39, 11, 92, 9, 36, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (69511) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [7, 38, 26, 12, 63, 37, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (142473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [70, 40, 44], ⟨areaIndex (0, 2, 8), false, ((mkRat (182233) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [29, 63, 94], ⟨areaIndex (0, 3, 7), true, ((mkRat (251009) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [31, 63, 90], ⟨areaIndex (0, 3, 9), true, ((mkRat (11213) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [96, 99, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (796123) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [65, 23, 29], ⟨areaIndex (2, 3, 7), true, ((mkRat (60537) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [51, 65, 23], ⟨areaIndex (3, 6, 7), false, ((mkRat (479) 4000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [65, 88, 72], ⟨areaIndex (2, 3, 8), true, ((mkRat (245993) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [97, 25, 12, 91, 98, 101, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (5373) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [97, 25, 12, 91, 100, 103], ⟨areaIndex (3, 8, 9), true, ((mkRat (164341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [42, 26, 82, 63, 98, 89], ⟨areaIndex (3, 6, 7), true, ((mkRat (93137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [42, 26, 82, 63, 95, 104, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (158689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 9, true⟩, [43, 106, 94, 63, 99, 95], ⟨areaIndex (0, 6, 9), true, ((mkRat (164587) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [44, 105, 12, 99, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (43249) 62500))⟩⟩]⟩, .baryZero ⟨(0, 3, 9), 6, 6, 7, false⟩ [109, 31, 108, 63, 94, 102, 107]⟩

def ppmp_node_rpmpmpEndInput : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rpmpmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rpmpmpEndSignData1 : List SignStep := (ppmp_node_rpmpmpEnd.signs.drop 0).take 8
def ppmp_node_rpmpmpEndFacts1 : List SFact := ppmp_node_rpmpmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rpmpmpEndFacts0
theorem ppmp_node_rpmpmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts0 ppmp_node_rpmpmpEndSignData1 = some ppmp_node_rpmpmpEndFacts1 := by
  decide +kernel

def ppmp_node_rpmpmpEndSignData2 : List SignStep := (ppmp_node_rpmpmpEnd.signs.drop 8).take 8
def ppmp_node_rpmpmpEndFacts2 : List SFact := ppmp_node_rpmpmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rpmpmpEndFacts1
theorem ppmp_node_rpmpmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts1 ppmp_node_rpmpmpEndSignData2 = some ppmp_node_rpmpmpEndFacts2 := by
  decide +kernel

def ppmp_node_rpmpmpEndSignData3 : List SignStep := (ppmp_node_rpmpmpEnd.signs.drop 16).take 8
def ppmp_node_rpmpmpEndFacts3 : List SFact := ppmp_node_rpmpmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rpmpmpEndFacts2
theorem ppmp_node_rpmpmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts2 ppmp_node_rpmpmpEndSignData3 = some ppmp_node_rpmpmpEndFacts3 := by
  decide +kernel

def ppmp_node_rpmpmpEndSignData4 : List SignStep := (ppmp_node_rpmpmpEnd.signs.drop 24).take 1
def ppmp_node_rpmpmpEndFacts4 : List SFact := ppmp_node_rpmpmpEndSignData4.reverse.flatMap SignStep.facts ++ ppmp_node_rpmpmpEndFacts3
theorem ppmp_node_rpmpmpEndSigns4_checked :
    replaySigns .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts3 ppmp_node_rpmpmpEndSignData4 = some ppmp_node_rpmpmpEndFacts4 := by
  decide +kernel

theorem ppmp_node_rpmpmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts0 ppmp_node_rpmpmpEnd.signs = some ppmp_node_rpmpmpEndFacts4 := by
  let chunks := ppmp_node_rpmpmpEndSignData1 ++ (ppmp_node_rpmpmpEndSignData2 ++ (ppmp_node_rpmpmpEndSignData3 ++ (ppmp_node_rpmpmpEndSignData4)))
  have hSteps : chunks = ppmp_node_rpmpmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts0 steps = some ppmp_node_rpmpmpEndFacts4)
    hSteps (replaySigns_compose ppmp_node_rpmpmpEndSigns1_checked (replaySigns_compose ppmp_node_rpmpmpEndSigns2_checked (replaySigns_compose ppmp_node_rpmpmpEndSigns3_checked (ppmp_node_rpmpmpEndSigns4_checked))))

theorem ppmp_node_rpmpmpEndSeeds0_checked :
    (listSlice ppmp_node_rpmpmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmpmpEndSeeds1_checked :
    (listSlice ppmp_node_rpmpmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmpmpEndSeeds2_checked :
    (listSlice ppmp_node_rpmpmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmpmpEndSeeds3_checked :
    (listSlice ppmp_node_rpmpmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmpmpEndSeeds4_checked :
    (listSlice ppmp_node_rpmpmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmpmpEndSeeds5_checked :
    (listSlice ppmp_node_rpmpmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmpmpEndSeeds6_checked :
    (listSlice ppmp_node_rpmpmpEnd.area.seeds (48,7)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmpmpEndSeeds_checked : ppmp_node_rpmpmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmpmpEndSeeds0_checked, ppmp_node_rpmpmpEndSeeds1_checked, ppmp_node_rpmpmpEndSeeds2_checked, ppmp_node_rpmpmpEndSeeds3_checked, ppmp_node_rpmpmpEndSeeds4_checked, ppmp_node_rpmpmpEndSeeds5_checked, ppmp_node_rpmpmpEndSeeds6_checked]

def ppmp_node_rpmpmpEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (40867815951) 250000000000))⟩,
    ⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨17, true, ((mkRat (318872542563) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (99587) 250000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨29, true, ((mkRat (21086650967) 125000000000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨48, true, ((mkRat (259889) 1000000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (279) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨23, false, ((mkRat (208274374561) 1000000000000))⟩,
    ⟨28, false, ((mkRat (892231) 1000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨37, false, ((mkRat (66521404349) 125000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨134, false, ((mkRat (26360338397) 40000000000))⟩,
    ⟨137, false, ((mkRat (101789) 200000))⟩,
    ⟨138, false, ((mkRat (167978097987) 200000000000))⟩,
    ⟨178, false, ((mkRat (138389949973) 200000000000))⟩,
    ⟨234, false, ((mkRat (33609508979) 50000000000))⟩,
    ⟨237, false, ((mkRat (82358502983) 250000000000))⟩,
    ⟨238, false, ((mkRat (37029505677) 62500000000))⟩,
    ⟨347, false, ((mkRat (11500019431) 25000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨28, true, ((mkRat (354693) 1000000))⟩,
    ⟨46, false, ((mkRat (803983) 1000000))⟩,
    ⟨68, false, ((mkRat (30533) 40000))⟩,
    ⟨246, false, ((mkRat (486191) 1000000))⟩,
    ⟨236, false, ((mkRat (28687) 200000))⟩,
    ⟨367, false, ((mkRat (28687) 200000))⟩,
    ⟨27, true, ((mkRat (90813) 500000))⟩,
    ⟨123, true, ((mkRat (131951) 500000))⟩,
    ⟨36, true, ((mkRat (191569) 1000000))⟩,
    ⟨234, true, ((mkRat (51279) 100000))⟩,
    ⟨236, true, ((mkRat (23337) 200000))⟩,
    ⟨37, true, ((mkRat (216463) 500000))⟩,
    ⟨39, true, ((mkRat (216463) 500000))⟩,
    ⟨347, true, ((mkRat (13751) 62500))⟩,
    ⟨139, true, ((mkRat (70401) 200000))⟩,
    ⟨238, true, ((mkRat (107167) 250000))⟩,
    ⟨137, true, ((mkRat (184117) 500000))⟩,
    ⟨368, true, ((mkRat (13731) 100000))⟩,
    ⟨368, false, ((mkRat (132849) 500000))⟩,
    ⟨247, true, ((mkRat (26191) 62500))⟩,
    ⟨348, true, ((mkRat (165243) 500000))⟩,
    ⟨67, true, ((mkRat (46127) 250000))⟩,
    ⟨146, true, ((mkRat (195311) 1000000))⟩,
    ⟨278, true, ((mkRat (253941) 1000000))⟩,
    ⟨178, true, ((mkRat (313109) 1000000))⟩,
    ⟨26, true, ((mkRat (106847) 1000000))⟩,
    ⟨268, false, ((mkRat (403501) 1000000))⟩,
    ⟨46, true, ((mkRat (302921) 500000))⟩,
    ⟨347, true, ((mkRat (55929) 250000))⟩,
    ⟨279, true, ((mkRat (22053) 125000))⟩,
    ⟨349, true, ((mkRat (135843) 1000000))⟩,
    ⟨126, true, ((mkRat (53891) 250000))⟩,
    ⟨246, true, ((mkRat (175171) 500000))⟩,
    ⟨268, true, ((mkRat (237991) 1000000))⟩,
    ⟨347, true, ((mkRat (297) 1250))⟩,
    ⟨69, true, ((mkRat (276081) 1000000))⟩,
    ⟨29, true, ((mkRat (71187) 250000))⟩,
    ⟨379, true, ((mkRat (51943) 500000))⟩,
    ⟨467, true, ((mkRat (226237) 1000000))⟩,
    ⟨67, true, ((mkRat (217449) 1000000))⟩,
    ⟨79, true, ((mkRat (69511) 250000))⟩,
    ⟨389, true, ((mkRat (142473) 1000000))⟩,
    ⟨28, false, ((mkRat (182233) 250000))⟩,
    ⟨37, true, ((mkRat (251009) 500000))⟩,
    ⟨39, true, ((mkRat (11213) 20000))⟩,
    ⟨38, true, ((mkRat (796123) 1000000))⟩,
    ⟨237, true, ((mkRat (60537) 200000))⟩,
    ⟨367, false, ((mkRat (479) 4000))⟩,
    ⟨238, true, ((mkRat (245993) 500000))⟩,
    ⟨379, true, ((mkRat (5373) 31250))⟩,
    ⟨389, true, ((mkRat (164341) 1000000))⟩,
    ⟨367, true, ((mkRat (93137) 1000000))⟩,
    ⟨679, true, ((mkRat (158689) 1000000))⟩,
    ⟨69, true, ((mkRat (164587) 500000))⟩,
    ⟨39, false, ((mkRat (43249) 62500))⟩]
theorem ppmp_node_rpmpmpEndRecords_eq : ppmp_node_rpmpmpEndRecords = ppmp_node_rpmpmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rpmpmpEndArea0_checked :
    ppmp_node_rpmpmpEnd.area.checkSlice .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts4 ppmp_node_rpmpmpEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmpEndArea1_checked :
    ppmp_node_rpmpmpEnd.area.checkSlice .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts4 ppmp_node_rpmpmpEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmpEndArea2_checked :
    ppmp_node_rpmpmpEnd.area.checkSlice .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts4 ppmp_node_rpmpmpEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmpEndArea3_checked :
    ppmp_node_rpmpmpEnd.area.checkSlice .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts4 ppmp_node_rpmpmpEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmpEndArea4_checked :
    ppmp_node_rpmpmpEnd.area.checkSlice .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts4 ppmp_node_rpmpmpEndRecords (48,7) = true := by
  decide +kernel

theorem ppmp_node_rpmpmpEndArea_checked :
    ppmp_node_rpmpmpEnd.area.check .ppmp ppmp_node_rpmpmpEndInput ppmp_node_rpmpmpEndFacts4 = true := by
  apply AreaStage.check_of_slices ppmp_node_rpmpmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 7)] ppmp_node_rpmpmpEndRecords_eq (by decide +kernel) ppmp_node_rpmpmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmpmpEndArea0_checked, ppmp_node_rpmpmpEndArea1_checked, ppmp_node_rpmpmpEndArea2_checked, ppmp_node_rpmpmpEndArea3_checked, ppmp_node_rpmpmpEndArea4_checked]

theorem ppmp_node_rpmpmpEnd_checked : ppmp_node_rpmpmpEnd.check .ppmp ppmp_node_rpmpmpEndInput (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rpmpmpEndSigns_checked ppmp_node_rpmpmpEndArea_checked
  rw [← ppmp_node_rpmpmpEndRecords_eq]
  decide +kernel

def ppmp_node_rpmpmp : Branch :=
  .area ppmp_node_rpmpmpEnd

theorem ppmp_node_rpmpmp_checked : ppmp_node_rpmpmp.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  change ppmp_node_rpmpmpEnd.check .ppmp ppmp_node_rpmpmpEndInput (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true
  rw [ppmp_node_rpmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
