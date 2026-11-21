module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmppmpppp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmppmppppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-1116326173) 62500000000)),
    .box (0, 3, 9) true ((mkRat (-53595778387) 125000000000)),
    .box (0, 4, 5) false ((mkRat (-89614346389) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-24358842507) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-15437002753) 100000000000)),
    .box (0, 5, 8) true ((mkRat (2453356499) 125000000000)),
    .box (0, 5, 9) true ((mkRat (-98608117) 31250000000)),
    .box (0, 7, 9) true ((mkRat (1814644737) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-33215585049) 250000000000)),
    .box (1, 3, 5) false ((mkRat (-11623416981) 500000000000)),
    .box (1, 3, 9) true ((mkRat (2987121753) 125000000000)),
    .box (1, 5, 7) true ((mkRat (-5193784617) 25000000000)),
    .box (1, 5, 8) true ((mkRat (-9170022339) 50000000000)),
    .box (1, 5, 9) true ((mkRat (-7540923321) 62500000000)),
    .box (1, 6, 8) true ((mkRat (63593941537) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (28195842537) 500000000000)),
    .box (2, 4, 9) false ((mkRat (14653839251) 250000000000)),
    .box (2, 5, 7) false ((mkRat (46169323593) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-14722134173) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-51643254799) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-80404548923) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-5518969177) 31250000000)),
    .box (4, 5, 7) true ((mkRat (-166780687023) 500000000000)),
    .box (4, 5, 9) true ((mkRat (3269190029) 500000000000)),
    .box (4, 6, 7) true ((mkRat (32259355679) 500000000000)),
    .box (5, 7, 9) true ((mkRat (448388431) 100000000000)),
    .box (6, 7, 9) true ((mkRat (30764355549) 500000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 8, ((0, 6, 8), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 7, 5, .triangle (0, 1, 2), 2, false⟩,
    .capacity ⟨(3, 5, 8), [6], 9, ((5, 8, 9), true)⟩ false ((mkRat (346631030399) 500000000000)),
    .plucker ⟨8, 2, 3, 5, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 3, 5, 6, 9⟩ ((6, 8, 9), true)],
    ⟨[(.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (915158659637) 1000000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (89243916621) 125000000000))),
    (.floor (0, 4, 8) false, ((mkRat (2957) 10000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (5, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 2, 7) true .box, ((mkRat (49195295123) 62500000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989654549003) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (787080277551) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (947057567369) 1000000000000))),
    (.cap (0, 5, 7) true .box, ((mkRat (8516143327) 20000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (699612094413) 1000000000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (381600452799) 1000000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (390450752017) 500000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (146556457597) 250000000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [29, 13, 3], ⟨areaIndex (0, 4, 6), false, ((mkRat (123531) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [30, 2, 8], ⟨areaIndex (3, 5, 7), false, ((mkRat (415081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [1, 8, 2, 5, 30], ⟨areaIndex (0, 4, 5), true, ((mkRat (408759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 7⟩), [38, 29, 14, 2, 4], ⟨areaIndex (3, 4, 5), false, ((mkRat (22181) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [40, 37, 13, 39, 1], ⟨areaIndex (4, 5, 6), false, ((mkRat (332719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [16, 17, 12, 22, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (129341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [17, 25, 18, 24, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (77179) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [19, 25, 20, 24, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (155969) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 6⟩), [17, 9, 5, 24, 32], ⟨areaIndex (4, 6, 7), true, ((mkRat (76877) 250000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 7), [2, 45, 8, 13, 4, 43, 37], ⟨areaIndex (3, 5, 7), true, ((mkRat (261747) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 7), [38, 37, 2, 45, 8, 13, 4], ⟨areaIndex (4, 5, 6), false, ((mkRat (36353) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 7), [0, 24, 10, 7, 4, 11, 28], ⟨areaIndex (3, 5, 6), true, ((mkRat (103973) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 4 7 8), [5, 25, 21, 7, 6, 24, 47], ⟨areaIndex (0, 7, 8), true, ((mkRat (176303) 500000))⟩⟩,
    ⟨.relation (.six 5 7 3 4 6 8), [13, 26, 20, 46, 15, 24, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (15997) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 5 7), [2, 44, 8, 50, 4, 25, 38], ⟨areaIndex (0, 6, 8), true, ((mkRat (148981) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [29, 2, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (60987) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [48, 2, 7], ⟨areaIndex (0, 3, 6), true, ((mkRat (289973) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [50, 53, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (149581) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [34, 4, 31], ⟨areaIndex (0, 7, 8), false, ((mkRat (634659) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [13, 48, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (351331) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 7)), [52, 46, 17], ⟨areaIndex (3, 4, 7), true, ((mkRat (467851) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [48, 50, 25], ⟨areaIndex (3, 5, 8), true, ((mkRat (356943) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [23, 42, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (315341) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [24, 25, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (341969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, false⟩, [29, 56, 39, 2, 30, 5], ⟨areaIndex (0, 5, 7), false, ((mkRat (366609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [29, 56, 39, 2, 4, 57], ⟨areaIndex (3, 5, 7), true, ((mkRat (290337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [30, 62, 8, 2, 29, 57], ⟨areaIndex (3, 4, 5), false, ((mkRat (466631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 7, 8, true⟩, [30, 62, 8, 2, 55, 34], ⟨areaIndex (5, 7, 8), false, ((mkRat (234983) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 6, 4, 7, true⟩, [61, 24, 9, 7, 5, 17], ⟨areaIndex (4, 6, 7), true, ((mkRat (357163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 6, 7, 8, false⟩, [61, 24, 9, 7, 49, 60], ⟨areaIndex (6, 7, 8), true, ((mkRat (176197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 0, 3, false⟩, [64, 66, 25, 24, 2, 4, 54], ⟨areaIndex (0, 3, 6), true, ((mkRat (170763) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [64, 66, 25, 24, 62, 58], ⟨areaIndex (3, 5, 6), true, ((mkRat (16011) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [64, 66, 25, 24, 17, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (39947) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 7, 8, true⟩, [64, 66, 25, 24, 64], ⟨areaIndex (6, 7, 8), false, ((mkRat (141983) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [29, 13, 67], ⟨areaIndex (0, 4, 6), false, ((mkRat (555129) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [13, 68, 69], ⟨areaIndex (3, 4, 5), true, ((mkRat (420823) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [63, 13, 69], ⟨areaIndex (3, 5, 6), false, ((mkRat (21737) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [13, 51, 20, 67, 71], ⟨areaIndex (3, 6, 8), true, ((mkRat (221563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [73, 70, 74, 24, 25], ⟨areaIndex (3, 6, 7), false, ((mkRat (309411) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 5), [1, 24, 72, 9, 2, 65, 75], ⟨areaIndex (0, 4, 5), true, ((mkRat (50891) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [72, 2, 76], ⟨areaIndex (0, 3, 4), true, ((mkRat (1022733) 1000000))⟩⟩]⟩, .interval 77 29⟩

def bittt_node_rpmppmppppEndInput : Box := [((mkRat (218077) 500000), (mkRat (934957) 1000000)), ((mkRat (218077) 500000), (mkRat (446771) 500000)), ((mkRat (104057) 1000000), (mkRat (398161) 1000000)), ((mkRat (99421) 1000000), (mkRat (213083) 1000000)), ((mkRat (11229) 50000), (mkRat (301227) 500000)), ((mkRat (58169) 500000), (mkRat (106417) 500000)), ((mkRat (380539) 1000000), (mkRat (47207) 62500)), ((mkRat (318597) 1000000), (mkRat (64271) 100000)), ((mkRat (901657) 1000000), 1), ((mkRat (232311) 500000), (mkRat (110113) 125000)), ((mkRat (508783) 1000000), (mkRat (440149) 500000)), ((mkRat (746863) 1000000), 1), ((mkRat (169353) 500000), (mkRat (94333) 125000)), ((mkRat (182311) 250000), (mkRat (86509) 100000))]

def bittt_node_rpmppmppppEndFacts0 : List SFact := (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmppmppppEndSignData1 : List SignStep := (bittt_node_rpmppmppppEnd.signs.drop 0).take 8
def bittt_node_rpmppmppppEndFacts1 : List SFact := bittt_node_rpmppmppppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmppppEndFacts0
theorem bittt_node_rpmppmppppEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmppmppppEndInput bittt_node_rpmppmppppEndFacts0 bittt_node_rpmppmppppEndSignData1 = some bittt_node_rpmppmppppEndFacts1 := by
  decide +kernel

def bittt_node_rpmppmppppEndSignData2 : List SignStep := (bittt_node_rpmppmppppEnd.signs.drop 8).take 8
def bittt_node_rpmppmppppEndFacts2 : List SFact := bittt_node_rpmppmppppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmppppEndFacts1
theorem bittt_node_rpmppmppppEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmppmppppEndInput bittt_node_rpmppmppppEndFacts1 bittt_node_rpmppmppppEndSignData2 = some bittt_node_rpmppmppppEndFacts2 := by
  decide +kernel

def bittt_node_rpmppmppppEndSignData3 : List SignStep := (bittt_node_rpmppmppppEnd.signs.drop 16).take 8
def bittt_node_rpmppmppppEndFacts3 : List SFact := bittt_node_rpmppmppppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmppppEndFacts2
theorem bittt_node_rpmppmppppEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmppmppppEndInput bittt_node_rpmppmppppEndFacts2 bittt_node_rpmppmppppEndSignData3 = some bittt_node_rpmppmppppEndFacts3 := by
  decide +kernel

def bittt_node_rpmppmppppEndSignData4 : List SignStep := (bittt_node_rpmppmppppEnd.signs.drop 24).take 8
def bittt_node_rpmppmppppEndFacts4 : List SFact := bittt_node_rpmppmppppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmppppEndFacts3
theorem bittt_node_rpmppmppppEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmppmppppEndInput bittt_node_rpmppmppppEndFacts3 bittt_node_rpmppmppppEndSignData4 = some bittt_node_rpmppmppppEndFacts4 := by
  decide +kernel

def bittt_node_rpmppmppppEndSignData5 : List SignStep := (bittt_node_rpmppmppppEnd.signs.drop 32).take 8
def bittt_node_rpmppmppppEndFacts5 : List SFact := bittt_node_rpmppmppppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmppppEndFacts4
theorem bittt_node_rpmppmppppEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmppmppppEndInput bittt_node_rpmppmppppEndFacts4 bittt_node_rpmppmppppEndSignData5 = some bittt_node_rpmppmppppEndFacts5 := by
  decide +kernel

def bittt_node_rpmppmppppEndSignData6 : List SignStep := (bittt_node_rpmppmppppEnd.signs.drop 40).take 2
def bittt_node_rpmppmppppEndFacts6 : List SFact := bittt_node_rpmppmppppEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmppppEndFacts5
theorem bittt_node_rpmppmppppEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmppmppppEndInput bittt_node_rpmppmppppEndFacts5 bittt_node_rpmppmppppEndSignData6 = some bittt_node_rpmppmppppEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmppmppppEndSigns_checked :
    replaySigns .bittt bittt_node_rpmppmppppEndInput bittt_node_rpmppmppppEndFacts0 bittt_node_rpmppmppppEnd.signs = some bittt_node_rpmppmppppEndFacts6 := by
  let chunks := bittt_node_rpmppmppppEndSignData1 ++ (bittt_node_rpmppmppppEndSignData2 ++ (bittt_node_rpmppmppppEndSignData3 ++ (bittt_node_rpmppmppppEndSignData4 ++ (bittt_node_rpmppmppppEndSignData5 ++ (bittt_node_rpmppmppppEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmppmppppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmppmppppEndInput bittt_node_rpmppmppppEndFacts0 steps = some bittt_node_rpmppmppppEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmppmppppEndSigns1_checked (replaySigns_compose bittt_node_rpmppmppppEndSigns2_checked (replaySigns_compose bittt_node_rpmppmppppEndSigns3_checked (replaySigns_compose bittt_node_rpmppmppppEndSigns4_checked (replaySigns_compose bittt_node_rpmppmppppEndSigns5_checked (bittt_node_rpmppmppppEndSigns6_checked))))))

theorem bittt_node_rpmppmppppEndSeeds0_checked :
    (listSlice bittt_node_rpmppmppppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmppppEndInput bittt_node_rpmppmppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmppppEndSeeds1_checked :
    (listSlice bittt_node_rpmppmppppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmppppEndInput bittt_node_rpmppmppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmppppEndSeeds2_checked :
    (listSlice bittt_node_rpmppmppppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmppppEndInput bittt_node_rpmppmppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmppppEndSeeds3_checked :
    (listSlice bittt_node_rpmppmppppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmppppEndInput bittt_node_rpmppmppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmppppEndSeeds4_checked :
    (listSlice bittt_node_rpmppmppppEnd.area.seeds (32,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmppppEndInput bittt_node_rpmppmppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmppppEndSeeds_checked : bittt_node_rpmppmppppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmppppEndInput bittt_node_rpmppmppppEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmppppEndSeeds0_checked, bittt_node_rpmppmppppEndSeeds1_checked, bittt_node_rpmppmppppEndSeeds2_checked, bittt_node_rpmppmppppEndSeeds3_checked, bittt_node_rpmppmppppEndSeeds4_checked]

def bittt_node_rpmppmppppEndRecords : Array Endpoint := #[⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (915158659637) 1000000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (89243916621) 125000000000))⟩,
    ⟨48, true, ((mkRat (2957) 10000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨27, false, ((mkRat (49195295123) 62500000000))⟩,
    ⟨34, false, ((mkRat (989654549003) 1000000000000))⟩,
    ⟨37, false, ((mkRat (787080277551) 1000000000000))⟩,
    ⟨38, false, ((mkRat (947057567369) 1000000000000))⟩,
    ⟨57, false, ((mkRat (8516143327) 20000000000))⟩,
    ⟨347, false, ((mkRat (699612094413) 1000000000000))⟩,
    ⟨378, false, ((mkRat (381600452799) 1000000000000))⟩,
    ⟨457, false, ((mkRat (390450752017) 500000000000))⟩,
    ⟨578, false, ((mkRat (146556457597) 250000000000))⟩,
    ⟨46, false, ((mkRat (123531) 200000))⟩,
    ⟨357, false, ((mkRat (415081) 1000000))⟩,
    ⟨45, true, ((mkRat (408759) 1000000))⟩,
    ⟨345, false, ((mkRat (22181) 40000))⟩,
    ⟨456, false, ((mkRat (332719) 1000000))⟩,
    ⟨459, true, ((mkRat (129341) 1000000))⟩,
    ⟨456, true, ((mkRat (77179) 500000))⟩,
    ⟨678, true, ((mkRat (155969) 1000000))⟩,
    ⟨467, true, ((mkRat (76877) 250000))⟩,
    ⟨357, true, ((mkRat (261747) 1000000))⟩,
    ⟨456, false, ((mkRat (36353) 125000))⟩,
    ⟨356, true, ((mkRat (103973) 1000000))⟩,
    ⟨78, true, ((mkRat (176303) 500000))⟩,
    ⟨368, true, ((mkRat (15997) 100000))⟩,
    ⟨68, true, ((mkRat (148981) 500000))⟩,
    ⟨345, false, ((mkRat (60987) 125000))⟩,
    ⟨36, true, ((mkRat (289973) 1000000))⟩,
    ⟨38, true, ((mkRat (149581) 200000))⟩,
    ⟨78, false, ((mkRat (634659) 1000000))⟩,
    ⟨345, true, ((mkRat (351331) 1000000))⟩,
    ⟨347, true, ((mkRat (467851) 1000000))⟩,
    ⟨358, true, ((mkRat (356943) 1000000))⟩,
    ⟨458, true, ((mkRat (315341) 1000000))⟩,
    ⟨578, true, ((mkRat (341969) 1000000))⟩,
    ⟨57, false, ((mkRat (366609) 1000000))⟩,
    ⟨357, true, ((mkRat (290337) 1000000))⟩,
    ⟨345, false, ((mkRat (466631) 1000000))⟩,
    ⟨578, false, ((mkRat (234983) 500000))⟩,
    ⟨467, true, ((mkRat (357163) 1000000))⟩,
    ⟨678, true, ((mkRat (176197) 1000000))⟩,
    ⟨36, true, ((mkRat (170763) 500000))⟩,
    ⟨356, true, ((mkRat (16011) 125000))⟩,
    ⟨456, true, ((mkRat (39947) 200000))⟩,
    ⟨678, false, ((mkRat (141983) 500000))⟩,
    ⟨46, false, ((mkRat (555129) 1000000))⟩,
    ⟨345, true, ((mkRat (420823) 1000000))⟩,
    ⟨356, false, ((mkRat (21737) 125000))⟩,
    ⟨368, true, ((mkRat (221563) 1000000))⟩,
    ⟨367, false, ((mkRat (309411) 1000000))⟩,
    ⟨45, true, ((mkRat (50891) 100000))⟩,
    ⟨34, true, ((mkRat (1022733) 1000000))⟩]
theorem bittt_node_rpmppmppppEndRecords_eq : bittt_node_rpmppmppppEndRecords = bittt_node_rpmppmppppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmppmppppEndArea0_checked :
    bittt_node_rpmppmppppEnd.area.checkSlice .bittt bittt_node_rpmppmppppEndInput bittt_node_rpmppmppppEndFacts6 bittt_node_rpmppmppppEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmppppEndArea1_checked :
    bittt_node_rpmppmppppEnd.area.checkSlice .bittt bittt_node_rpmppmppppEndInput bittt_node_rpmppmppppEndFacts6 bittt_node_rpmppmppppEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmppppEndArea2_checked :
    bittt_node_rpmppmppppEnd.area.checkSlice .bittt bittt_node_rpmppmppppEndInput bittt_node_rpmppmppppEndFacts6 bittt_node_rpmppmppppEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmppppEndArea3_checked :
    bittt_node_rpmppmppppEnd.area.checkSlice .bittt bittt_node_rpmppmppppEndInput bittt_node_rpmppmppppEndFacts6 bittt_node_rpmppmppppEndRecords (36,5) = true := by
  decide +kernel

theorem bittt_node_rpmppmppppEndArea_checked :
    bittt_node_rpmppmppppEnd.area.check .bittt bittt_node_rpmppmppppEndInput bittt_node_rpmppmppppEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmppmppppEndRecords [(0, 12), (12, 12), (24, 12), (36, 5)] bittt_node_rpmppmppppEndRecords_eq (by decide +kernel) bittt_node_rpmppmppppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmppppEndArea0_checked, bittt_node_rpmppmppppEndArea1_checked, bittt_node_rpmppmppppEndArea2_checked, bittt_node_rpmppmppppEndArea3_checked]

theorem bittt_node_rpmppmppppEnd_checked : bittt_node_rpmppmppppEnd.check .bittt bittt_node_rpmppmppppEndInput (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmppmppppEndSigns_checked bittt_node_rpmppmppppEndArea_checked
  rw [← bittt_node_rpmppmppppEndRecords_eq]
  decide +kernel

def bittt_node_rpmppmpppp : Branch :=
  .area bittt_node_rpmppmppppEnd

theorem bittt_node_rpmppmpppp_checked : bittt_node_rpmppmpppp.check .bittt [((mkRat (218077) 500000), (mkRat (934957) 1000000)), ((mkRat (218077) 500000), (mkRat (446771) 500000)), ((mkRat (104057) 1000000), (mkRat (398161) 1000000)), ((mkRat (99421) 1000000), (mkRat (213083) 1000000)), ((mkRat (11229) 50000), (mkRat (301227) 500000)), ((mkRat (58169) 500000), (mkRat (106417) 500000)), ((mkRat (380539) 1000000), (mkRat (47207) 62500)), ((mkRat (318597) 1000000), (mkRat (64271) 100000)), ((mkRat (901657) 1000000), 1), ((mkRat (232311) 500000), (mkRat (110113) 125000)), ((mkRat (508783) 1000000), (mkRat (440149) 500000)), ((mkRat (746863) 1000000), 1), ((mkRat (169353) 500000), (mkRat (94333) 125000)), ((mkRat (182311) 250000), (mkRat (86509) 100000))] (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  change bittt_node_rpmppmppppEnd.check .bittt bittt_node_rpmppmppppEndInput (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true
  rw [bittt_node_rpmppmppppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
