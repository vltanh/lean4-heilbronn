module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmpm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmpmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-10459821109) 113375000000)),
    .box (0, 4, 6) false ((mkRat (-22419959771) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 0, ((0, 3, 5), true)⟩ 0 2 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (166335199) 250000000)),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), true),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨3, 0, 2, 5, 6⟩ ((0, 3, 6), true),
    .plucker ⟨5, 0, 1, 8, 9⟩ ((5, 8, 9), false),
    .plucker ⟨6, 0, 1, 4, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 1, 4, 5, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 3, 5, 9⟩ ((0, 7, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 3, 5, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false)],
   .cluster 3 8 0 5 6 9⟩

def bittt_node_rmmppppmmpmEndInput : Box := [((mkRat (154341) 500000), 1), ((mkRat (59461) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (1569) 10000), (mkRat (32323) 50000)), ((mkRat (39877) 250000), (mkRat (749931) 1000000)), ((mkRat (2907) 8000), (mkRat (907) 1000)), ((mkRat (210639) 1000000), (mkRat (657271) 1000000)), ((mkRat (733413) 1000000), 1), ((mkRat (423917) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (106621) 125000)), ((mkRat (435511) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmpmEndFacts0 : List SFact := (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmmppppmmpmEndSignData1 : List SignStep := (bittt_node_rmmppppmmpmEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmpmEndFacts1 : List SFact := bittt_node_rmmppppmmpmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpmEndFacts0
theorem bittt_node_rmmppppmmpmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmpmEndInput bittt_node_rmmppppmmpmEndFacts0 bittt_node_rmmppppmmpmEndSignData1 = some bittt_node_rmmppppmmpmEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmpmEndSignData2 : List SignStep := (bittt_node_rmmppppmmpmEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmpmEndFacts2 : List SFact := bittt_node_rmmppppmmpmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpmEndFacts1
theorem bittt_node_rmmppppmmpmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmpmEndInput bittt_node_rmmppppmmpmEndFacts1 bittt_node_rmmppppmmpmEndSignData2 = some bittt_node_rmmppppmmpmEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmpmEndSignData3 : List SignStep := (bittt_node_rmmppppmmpmEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmpmEndFacts3 : List SFact := bittt_node_rmmppppmmpmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpmEndFacts2
theorem bittt_node_rmmppppmmpmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmpmEndInput bittt_node_rmmppppmmpmEndFacts2 bittt_node_rmmppppmmpmEndSignData3 = some bittt_node_rmmppppmmpmEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmpmEndSignData4 : List SignStep := (bittt_node_rmmppppmmpmEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmpmEndFacts4 : List SFact := bittt_node_rmmppppmmpmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpmEndFacts3
theorem bittt_node_rmmppppmmpmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmpmEndInput bittt_node_rmmppppmmpmEndFacts3 bittt_node_rmmppppmmpmEndSignData4 = some bittt_node_rmmppppmmpmEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmpmEndSignData5 : List SignStep := (bittt_node_rmmppppmmpmEnd.signs.drop 32).take 6
def bittt_node_rmmppppmmpmEndFacts5 : List SFact := bittt_node_rmmppppmmpmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpmEndFacts4
theorem bittt_node_rmmppppmmpmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmpmEndInput bittt_node_rmmppppmmpmEndFacts4 bittt_node_rmmppppmmpmEndSignData5 = some bittt_node_rmmppppmmpmEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmpmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmpmEndInput bittt_node_rmmppppmmpmEndFacts0 bittt_node_rmmppppmmpmEnd.signs = some bittt_node_rmmppppmmpmEndFacts5 := by
  let chunks := bittt_node_rmmppppmmpmEndSignData1 ++ (bittt_node_rmmppppmmpmEndSignData2 ++ (bittt_node_rmmppppmmpmEndSignData3 ++ (bittt_node_rmmppppmmpmEndSignData4 ++ (bittt_node_rmmppppmmpmEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmpmEndInput bittt_node_rmmppppmmpmEndFacts0 steps = some bittt_node_rmmppppmmpmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmpmEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmpmEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmpmEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmpmEndSigns4_checked (bittt_node_rmmppppmmpmEndSigns5_checked)))))

theorem bittt_node_rmmppppmmpmEnd_checked : bittt_node_rmmppppmmpmEnd.check .bittt bittt_node_rmmppppmmpmEndInput (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmmppppmmpmEndSigns_checked
  decide +kernel

def bittt_node_rmmppppmmpm : Branch :=
  .geometry bittt_node_rmmppppmmpmEnd

theorem bittt_node_rmmppppmmpm_checked : bittt_node_rmmppppmmpm.check .bittt [((mkRat (154341) 500000), 1), ((mkRat (59461) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (1569) 10000), (mkRat (32323) 50000)), ((mkRat (39877) 250000), (mkRat (749931) 1000000)), ((mkRat (2907) 8000), (mkRat (907) 1000)), ((mkRat (210639) 1000000), (mkRat (657271) 1000000)), ((mkRat (733413) 1000000), 1), ((mkRat (423917) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (106621) 125000)), ((mkRat (435511) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  change bittt_node_rmmppppmmpmEnd.check .bittt bittt_node_rmmppppmmpmEndInput (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true
  rw [bittt_node_rmmppppmmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
