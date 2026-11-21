module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmmmmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmmmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-27896092923) 226750000000)),
    .box (0, 3, 9) true ((mkRat (-26816331823) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-5190870397) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-259738433) 100000000000)),
    .box (1, 5, 8) true ((mkRat (41293305523) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-8895648083) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (4211253991) 250000000000)),
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 7, 5, .triangle (0, 1, 2), 1, true⟩,
    .line ⟨6, 8, 5, .triangle (0, 1, 2), 1, true⟩,
    .capacity ⟨(0, 4, 8), [5, 6], 9, ((0, 8, 9), false)⟩ false ((mkRat (410923647) 500000000)),
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (67287479187) 100000000000)),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 0, 1, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 3, 5, 9⟩ ((0, 7, 9), true),
    .plucker ⟨7, 0, 5, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((5, 8, 9), false),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), false)],
   .cluster 0 4 7 9 5 6⟩

def bittt_node_rmmppppmmmmmmEndInput : Box := [((mkRat (347) 500), 1), ((mkRat (324749) 1000000), (mkRat (918801) 1000000)), ((mkRat (5057) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (39701) 100000)), ((mkRat (12391) 100000), (mkRat (520423) 1000000)), ((mkRat (66491) 200000), (mkRat (176571) 250000)), ((mkRat (62827) 200000), (mkRat (170439) 200000)), ((mkRat (245049) 1000000), (mkRat (660503) 1000000)), ((mkRat (215771) 250000), 1), ((mkRat (107851) 250000), (mkRat (869183) 1000000)), ((mkRat (403393) 1000000), (mkRat (219729) 250000)), ((mkRat (306821) 500000), 1), ((mkRat (88157) 250000), (mkRat (848323) 1000000)), ((mkRat (459647) 1000000), (mkRat (881667) 1000000))]

def bittt_node_rmmppppmmmmmmEndFacts0 : List SFact := (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmmppppmmmmmmEndSignData1 : List SignStep := (bittt_node_rmmppppmmmmmmEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmmmmmEndFacts1 : List SFact := bittt_node_rmmppppmmmmmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmmEndFacts0
theorem bittt_node_rmmppppmmmmmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmmEndInput bittt_node_rmmppppmmmmmmEndFacts0 bittt_node_rmmppppmmmmmmEndSignData1 = some bittt_node_rmmppppmmmmmmEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmmEndSignData2 : List SignStep := (bittt_node_rmmppppmmmmmmEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmmmmmEndFacts2 : List SFact := bittt_node_rmmppppmmmmmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmmEndFacts1
theorem bittt_node_rmmppppmmmmmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmmEndInput bittt_node_rmmppppmmmmmmEndFacts1 bittt_node_rmmppppmmmmmmEndSignData2 = some bittt_node_rmmppppmmmmmmEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmmEndSignData3 : List SignStep := (bittt_node_rmmppppmmmmmmEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmmmmmEndFacts3 : List SFact := bittt_node_rmmppppmmmmmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmmEndFacts2
theorem bittt_node_rmmppppmmmmmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmmEndInput bittt_node_rmmppppmmmmmmEndFacts2 bittt_node_rmmppppmmmmmmEndSignData3 = some bittt_node_rmmppppmmmmmmEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmmEndSignData4 : List SignStep := (bittt_node_rmmppppmmmmmmEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmmmmmEndFacts4 : List SFact := bittt_node_rmmppppmmmmmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmmEndFacts3
theorem bittt_node_rmmppppmmmmmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmmEndInput bittt_node_rmmppppmmmmmmEndFacts3 bittt_node_rmmppppmmmmmmEndSignData4 = some bittt_node_rmmppppmmmmmmEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmmmEndSignData5 : List SignStep := (bittt_node_rmmppppmmmmmmEnd.signs.drop 32).take 8
def bittt_node_rmmppppmmmmmmEndFacts5 : List SFact := bittt_node_rmmppppmmmmmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmmEndFacts4
theorem bittt_node_rmmppppmmmmmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmmEndInput bittt_node_rmmppppmmmmmmEndFacts4 bittt_node_rmmppppmmmmmmEndSignData5 = some bittt_node_rmmppppmmmmmmEndFacts5 := by
  decide +kernel

def bittt_node_rmmppppmmmmmmEndSignData6 : List SignStep := (bittt_node_rmmppppmmmmmmEnd.signs.drop 40).take 2
def bittt_node_rmmppppmmmmmmEndFacts6 : List SFact := bittt_node_rmmppppmmmmmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmmEndFacts5
theorem bittt_node_rmmppppmmmmmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmmEndInput bittt_node_rmmppppmmmmmmEndFacts5 bittt_node_rmmppppmmmmmmEndSignData6 = some bittt_node_rmmppppmmmmmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmmEndInput bittt_node_rmmppppmmmmmmEndFacts0 bittt_node_rmmppppmmmmmmEnd.signs = some bittt_node_rmmppppmmmmmmEndFacts6 := by
  let chunks := bittt_node_rmmppppmmmmmmEndSignData1 ++ (bittt_node_rmmppppmmmmmmEndSignData2 ++ (bittt_node_rmmppppmmmmmmEndSignData3 ++ (bittt_node_rmmppppmmmmmmEndSignData4 ++ (bittt_node_rmmppppmmmmmmEndSignData5 ++ (bittt_node_rmmppppmmmmmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rmmppppmmmmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmmmEndInput bittt_node_rmmppppmmmmmmEndFacts0 steps = some bittt_node_rmmppppmmmmmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmmmEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmmmmmEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmmmmmEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmmmmmEndSigns4_checked (replaySigns_compose bittt_node_rmmppppmmmmmmEndSigns5_checked (bittt_node_rmmppppmmmmmmEndSigns6_checked))))))

theorem bittt_node_rmmppppmmmmmmEnd_checked : bittt_node_rmmppppmmmmmmEnd.check .bittt bittt_node_rmmppppmmmmmmEndInput (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmmppppmmmmmmEndSigns_checked
  decide +kernel

def bittt_node_rmmppppmmmmmm : Branch :=
  .geometry bittt_node_rmmppppmmmmmmEnd

theorem bittt_node_rmmppppmmmmmm_checked : bittt_node_rmmppppmmmmmm.check .bittt [((mkRat (347) 500), 1), ((mkRat (324749) 1000000), (mkRat (918801) 1000000)), ((mkRat (5057) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (39701) 100000)), ((mkRat (12391) 100000), (mkRat (520423) 1000000)), ((mkRat (66491) 200000), (mkRat (176571) 250000)), ((mkRat (62827) 200000), (mkRat (170439) 200000)), ((mkRat (245049) 1000000), (mkRat (660503) 1000000)), ((mkRat (215771) 250000), 1), ((mkRat (107851) 250000), (mkRat (869183) 1000000)), ((mkRat (403393) 1000000), (mkRat (219729) 250000)), ((mkRat (306821) 500000), 1), ((mkRat (88157) 250000), (mkRat (848323) 1000000)), ((mkRat (459647) 1000000), (mkRat (881667) 1000000))] (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  change bittt_node_rmmppppmmmmmmEnd.check .bittt bittt_node_rmmppppmmmmmmEndInput (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true
  rw [bittt_node_rmmppppmmmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
