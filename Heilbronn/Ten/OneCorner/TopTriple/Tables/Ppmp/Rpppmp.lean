module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpppmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rpppmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(4, 6, 7), [], 0, ((0, 4, 6), false)⟩ 0 2 true,
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.floor (0, 1, 7) false, ((mkRat (318872542563) 1000000000000))),
    (.floor (0, 1, 9) false, ((mkRat (150080382441) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (27433481329) 200000000000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 8) false .box, ((mkRat (197321611703) 250000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (892231) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (547038425103) 1000000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (892231) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66521404349) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (309533927021) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (26360338397) 40000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (101789) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (167978097987) 200000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (138389949973) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [22, 2, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (4201) 12500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [44, 30, 9], ⟨areaIndex (0, 3, 6), false, ((mkRat (86543) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [46, 25, 13], ⟨areaIndex (1, 4, 6), false, ((mkRat (108267) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [49, 31, 15], ⟨areaIndex (1, 6, 8), false, ((mkRat (653891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 9, 6, 8, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (11081) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [15, 52, 20, 0, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (173533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 6, 8⟩), [11, 20, 14, 15, 49], ⟨areaIndex (1, 2, 6), true, ((mkRat (12241) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [26, 58, 25, 14, 46], ⟨areaIndex (2, 6, 8), true, ((mkRat (2491) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [27, 0, 15, 5, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (36469) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [27, 0, 15, 5, 47], ⟨areaIndex (0, 3, 6), true, ((mkRat (191569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [47, 53, 15, 5, 0], ⟨areaIndex (3, 4, 6), false, ((mkRat (170637) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [24, 5, 28, 3, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (45441) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [29, 7, 32, 5, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (87389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [24, 17, 32, 11, 48], ⟨areaIndex (2, 3, 8), true, ((mkRat (3797) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [63, 56, 25, 5, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (31031) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [63, 56, 25, 5, 62], ⟨areaIndex (0, 2, 4), true, ((mkRat (405639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 7⟩), [65, 21, 32, 14, 49], ⟨areaIndex (2, 7, 8), true, ((mkRat (63649) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [68, 18, 35, 14, 50], ⟨areaIndex (2, 4, 8), true, ((mkRat (59387) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 6, 9⟩), [59, 22, 14, 38, 55], ⟨areaIndex (2, 8, 9), true, ((mkRat (60689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [32, 18, 35, 17, 51], ⟨areaIndex (1, 7, 8), true, ((mkRat (313109) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 8), [32, 57, 71, 61, 17, 9, 48], ⟨areaIndex (0, 6, 8), true, ((mkRat (13819) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [11, 9, 23, 1, 15, 4, 44], ⟨areaIndex (1, 2, 6), true, ((mkRat (32113) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [12, 9, 25, 1, 73, 8, 54], ⟨areaIndex (0, 2, 7), true, ((mkRat (15883) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [60, 9, 66, 1, 15, 8, 44], ⟨areaIndex (1, 4, 6), true, ((mkRat (67053) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [60, 9, 66, 1, 15, 8, 54], ⟨areaIndex (0, 3, 7), true, ((mkRat (32959) 100000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [63, 9, 25, 76, 23, 8, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (39083) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [67, 15, 25, 0, 56, 11, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (172817) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 6 8), [25, 17, 34, 11, 69, 15, 47], ⟨areaIndex (2, 6, 8), true, ((mkRat (197913) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 3 4 7 9), [64, 22, 36, 17, 33, 18, 50], ⟨areaIndex (3, 4, 9), true, ((mkRat (25853) 200000))⟩⟩,
    ⟨.relation (.six 2 7 0 1 3 8), [0, 68, 17, 74, 52, 24, 45], ⟨areaIndex (1, 2, 7), true, ((mkRat (20011) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [52, 80, 22, 5, 10, 60, 51], ⟨areaIndex (0, 1, 9), true, ((mkRat (64023) 250000))⟩⟩,
    ⟨.relation (.six 3 7 0 1 8 9), [22, 76, 10, 16, 82, 32, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (101883) 1000000))⟩⟩,
    ⟨.relation (.six 3 7 0 2 6 8), [78, 32, 79, 76, 72, 24, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (11993) 100000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 7 8), [81, 37, 68, 19, 14, 36, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (153417) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [16, 37, 32, 19, 17, 36, 50], ⟨areaIndex (3, 4, 9), true, ((mkRat (143273) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [60, 39, 18, 83, 17, 36, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (83537) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 6), [60, 38, 77, 22, 15, 37, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (35063) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [22, 82, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (110523) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [84, 61, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (404499) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [87, 22, 39], ⟨areaIndex (1, 7, 8), true, ((mkRat (176537) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [85, 70, 37], ⟨areaIndex (2, 4, 8), true, ((mkRat (73559) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [86, 88, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (15061) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [43, 79, 72, 78, 90, 24, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (10131) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 8, true⟩, [44, 94, 9, 61, 89, 17, 91], ⟨areaIndex (1, 6, 8), true, ((mkRat (439767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [46, 25, 75, 73, 17, 65, 93], ⟨areaIndex (3, 6, 8), true, ((mkRat (69983) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 4, true⟩, [49, 96, 95, 15, 46, 63, 92], ⟨areaIndex (2, 4, 6), false, ((mkRat (45239) 500000))⟩⟩]⟩, .interval 25 97⟩

def ppmp_node_rpppmpEndInput : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rpppmpEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rpppmpEndSignData1 : List SignStep := (ppmp_node_rpppmpEnd.signs.drop 0).take 8
def ppmp_node_rpppmpEndFacts1 : List SFact := ppmp_node_rpppmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rpppmpEndFacts0
theorem ppmp_node_rpppmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rpppmpEndInput ppmp_node_rpppmpEndFacts0 ppmp_node_rpppmpEndSignData1 = some ppmp_node_rpppmpEndFacts1 := by
  decide +kernel

def ppmp_node_rpppmpEndSignData2 : List SignStep := (ppmp_node_rpppmpEnd.signs.drop 8).take 8
def ppmp_node_rpppmpEndFacts2 : List SFact := ppmp_node_rpppmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rpppmpEndFacts1
theorem ppmp_node_rpppmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rpppmpEndInput ppmp_node_rpppmpEndFacts1 ppmp_node_rpppmpEndSignData2 = some ppmp_node_rpppmpEndFacts2 := by
  decide +kernel

def ppmp_node_rpppmpEndSignData3 : List SignStep := (ppmp_node_rpppmpEnd.signs.drop 16).take 8
def ppmp_node_rpppmpEndFacts3 : List SFact := ppmp_node_rpppmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rpppmpEndFacts2
theorem ppmp_node_rpppmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rpppmpEndInput ppmp_node_rpppmpEndFacts2 ppmp_node_rpppmpEndSignData3 = some ppmp_node_rpppmpEndFacts3 := by
  decide +kernel

def ppmp_node_rpppmpEndSignData4 : List SignStep := (ppmp_node_rpppmpEnd.signs.drop 24).take 1
def ppmp_node_rpppmpEndFacts4 : List SFact := ppmp_node_rpppmpEndSignData4.reverse.flatMap SignStep.facts ++ ppmp_node_rpppmpEndFacts3
theorem ppmp_node_rpppmpEndSigns4_checked :
    replaySigns .ppmp ppmp_node_rpppmpEndInput ppmp_node_rpppmpEndFacts3 ppmp_node_rpppmpEndSignData4 = some ppmp_node_rpppmpEndFacts4 := by
  decide +kernel

theorem ppmp_node_rpppmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rpppmpEndInput ppmp_node_rpppmpEndFacts0 ppmp_node_rpppmpEnd.signs = some ppmp_node_rpppmpEndFacts4 := by
  let chunks := ppmp_node_rpppmpEndSignData1 ++ (ppmp_node_rpppmpEndSignData2 ++ (ppmp_node_rpppmpEndSignData3 ++ (ppmp_node_rpppmpEndSignData4)))
  have hSteps : chunks = ppmp_node_rpppmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rpppmpEndInput ppmp_node_rpppmpEndFacts0 steps = some ppmp_node_rpppmpEndFacts4)
    hSteps (replaySigns_compose ppmp_node_rpppmpEndSigns1_checked (replaySigns_compose ppmp_node_rpppmpEndSigns2_checked (replaySigns_compose ppmp_node_rpppmpEndSigns3_checked (ppmp_node_rpppmpEndSigns4_checked))))

theorem ppmp_node_rpppmpEndSeeds0_checked :
    (listSlice ppmp_node_rpppmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppmpEndInput ppmp_node_rpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpppmpEndSeeds1_checked :
    (listSlice ppmp_node_rpppmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppmpEndInput ppmp_node_rpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpppmpEndSeeds2_checked :
    (listSlice ppmp_node_rpppmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppmpEndInput ppmp_node_rpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpppmpEndSeeds3_checked :
    (listSlice ppmp_node_rpppmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppmpEndInput ppmp_node_rpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpppmpEndSeeds4_checked :
    (listSlice ppmp_node_rpppmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppmpEndInput ppmp_node_rpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpppmpEndSeeds5_checked :
    (listSlice ppmp_node_rpppmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppmpEndInput ppmp_node_rpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpppmpEndSeeds6_checked :
    (listSlice ppmp_node_rpppmpEnd.area.seeds (48,4)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppmpEndInput ppmp_node_rpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpppmpEndSeeds_checked : ppmp_node_rpppmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppmpEndInput ppmp_node_rpppmpEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpppmpEndSeeds0_checked, ppmp_node_rpppmpEndSeeds1_checked, ppmp_node_rpppmpEndSeeds2_checked, ppmp_node_rpppmpEndSeeds3_checked, ppmp_node_rpppmpEndSeeds4_checked, ppmp_node_rpppmpEndSeeds5_checked, ppmp_node_rpppmpEndSeeds6_checked]

def ppmp_node_rpppmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨17, true, ((mkRat (318872542563) 1000000000000))⟩,
    ⟨19, true, ((mkRat (150080382441) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (27433481329) 200000000000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨18, false, ((mkRat (197321611703) 250000000000))⟩,
    ⟨24, false, ((mkRat (892231) 1000000))⟩,
    ⟨27, false, ((mkRat (547038425103) 1000000000000))⟩,
    ⟨28, false, ((mkRat (892231) 1000000))⟩,
    ⟨37, false, ((mkRat (66521404349) 125000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨124, false, ((mkRat (309533927021) 500000000000))⟩,
    ⟨134, false, ((mkRat (26360338397) 40000000000))⟩,
    ⟨137, false, ((mkRat (101789) 200000))⟩,
    ⟨138, false, ((mkRat (167978097987) 200000000000))⟩,
    ⟨178, false, ((mkRat (138389949973) 200000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨18, true, ((mkRat (4201) 12500))⟩,
    ⟨36, false, ((mkRat (86543) 250000))⟩,
    ⟨146, false, ((mkRat (108267) 250000))⟩,
    ⟨168, false, ((mkRat (653891) 1000000))⟩,
    ⟨46, true, ((mkRat (11081) 40000))⟩,
    ⟨16, true, ((mkRat (173533) 1000000))⟩,
    ⟨126, true, ((mkRat (12241) 100000))⟩,
    ⟨268, true, ((mkRat (2491) 15625))⟩,
    ⟨134, true, ((mkRat (36469) 100000))⟩,
    ⟨36, true, ((mkRat (191569) 1000000))⟩,
    ⟨346, false, ((mkRat (170637) 500000))⟩,
    ⟨234, true, ((mkRat (45441) 250000))⟩,
    ⟨347, true, ((mkRat (87389) 500000))⟩,
    ⟨238, true, ((mkRat (3797) 25000))⟩,
    ⟨346, true, ((mkRat (31031) 200000))⟩,
    ⟨24, true, ((mkRat (405639) 1000000))⟩,
    ⟨278, true, ((mkRat (63649) 500000))⟩,
    ⟨248, true, ((mkRat (59387) 200000))⟩,
    ⟨289, true, ((mkRat (60689) 500000))⟩,
    ⟨178, true, ((mkRat (313109) 1000000))⟩,
    ⟨68, true, ((mkRat (13819) 50000))⟩,
    ⟨126, true, ((mkRat (32113) 250000))⟩,
    ⟨27, true, ((mkRat (15883) 50000))⟩,
    ⟨146, true, ((mkRat (67053) 250000))⟩,
    ⟨37, true, ((mkRat (32959) 100000))⟩,
    ⟨346, true, ((mkRat (39083) 200000))⟩,
    ⟨26, true, ((mkRat (172817) 1000000))⟩,
    ⟨268, true, ((mkRat (197913) 1000000))⟩,
    ⟨349, true, ((mkRat (25853) 200000))⟩,
    ⟨127, true, ((mkRat (20011) 62500))⟩,
    ⟨19, true, ((mkRat (64023) 250000))⟩,
    ⟨379, true, ((mkRat (101883) 1000000))⟩,
    ⟨367, true, ((mkRat (11993) 100000))⟩,
    ⟨249, true, ((mkRat (153417) 1000000))⟩,
    ⟨349, true, ((mkRat (143273) 1000000))⟩,
    ⟨179, true, ((mkRat (83537) 500000))⟩,
    ⟨389, true, ((mkRat (35063) 250000))⟩,
    ⟨18, true, ((mkRat (110523) 250000))⟩,
    ⟨37, true, ((mkRat (404499) 1000000))⟩,
    ⟨178, true, ((mkRat (176537) 500000))⟩,
    ⟨248, true, ((mkRat (73559) 200000))⟩,
    ⟨348, true, ((mkRat (15061) 40000))⟩,
    ⟨367, true, ((mkRat (10131) 62500))⟩,
    ⟨168, true, ((mkRat (439767) 1000000))⟩,
    ⟨368, true, ((mkRat (69983) 250000))⟩,
    ⟨246, false, ((mkRat (45239) 500000))⟩]
theorem ppmp_node_rpppmpEndRecords_eq : ppmp_node_rpppmpEndRecords = ppmp_node_rpppmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rpppmpEndArea0_checked :
    ppmp_node_rpppmpEnd.area.checkSlice .ppmp ppmp_node_rpppmpEndInput ppmp_node_rpppmpEndFacts4 ppmp_node_rpppmpEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmpEndArea1_checked :
    ppmp_node_rpppmpEnd.area.checkSlice .ppmp ppmp_node_rpppmpEndInput ppmp_node_rpppmpEndFacts4 ppmp_node_rpppmpEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmpEndArea2_checked :
    ppmp_node_rpppmpEnd.area.checkSlice .ppmp ppmp_node_rpppmpEndInput ppmp_node_rpppmpEndFacts4 ppmp_node_rpppmpEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmpEndArea3_checked :
    ppmp_node_rpppmpEnd.area.checkSlice .ppmp ppmp_node_rpppmpEndInput ppmp_node_rpppmpEndFacts4 ppmp_node_rpppmpEndRecords (36,10) = true := by
  decide +kernel

theorem ppmp_node_rpppmpEndArea_checked :
    ppmp_node_rpppmpEnd.area.check .ppmp ppmp_node_rpppmpEndInput ppmp_node_rpppmpEndFacts4 = true := by
  apply AreaStage.check_of_slices ppmp_node_rpppmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 10)] ppmp_node_rpppmpEndRecords_eq (by decide +kernel) ppmp_node_rpppmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpppmpEndArea0_checked, ppmp_node_rpppmpEndArea1_checked, ppmp_node_rpppmpEndArea2_checked, ppmp_node_rpppmpEndArea3_checked]

theorem ppmp_node_rpppmpEnd_checked : ppmp_node_rpppmpEnd.check .ppmp ppmp_node_rpppmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rpppmpEndSigns_checked ppmp_node_rpppmpEndArea_checked
  rw [← ppmp_node_rpppmpEndRecords_eq]
  decide +kernel

def ppmp_node_rpppmp : Branch :=
  .area ppmp_node_rpppmpEnd

theorem ppmp_node_rpppmp_checked : ppmp_node_rpppmp.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  change ppmp_node_rpppmpEnd.check .ppmp ppmp_node_rpppmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true
  rw [ppmp_node_rpppmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
