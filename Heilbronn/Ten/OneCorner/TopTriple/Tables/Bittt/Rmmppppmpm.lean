module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmpm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmpmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (16618751) 625000000)),
    .box (0, 3, 6) true ((mkRat (784219911) 20000000000)),
    .box (0, 3, 9) true ((mkRat (-9457220869) 20000000000)),
    .box (0, 4, 6) false ((mkRat (-48555959499) 200000000000)),
    .box (0, 4, 9) false ((mkRat (7910288307) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-23406186177) 200000000000)),
    .box (1, 3, 9) true ((mkRat (-86475937) 40000000000)),
    .box (1, 6, 7) true ((mkRat (1301285707) 100000000000)),
    .box (1, 6, 8) true ((mkRat (-3957378597) 62500000000)),
    .box (1, 6, 9) true ((mkRat (28073451163) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-4293209857) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-24875994473) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (5239257921) 200000000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (306779965037) 500000000000)),
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), true),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), true),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((0, 5, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 3, 5, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨9, 0, 1, 5, 6⟩ ((0, 6, 9), true)],
   .cluster 0 3 8 9 5 6⟩

def bittt_node_rmmppppmpmEndInput : Box := [((mkRat (77999) 200000), (mkRat (183447) 200000)), ((mkRat (77999) 200000), (mkRat (183447) 200000)), ((mkRat (95631) 1000000), (mkRat (6179) 20000)), ((mkRat (95631) 1000000), (mkRat (400683) 1000000)), ((mkRat (219447) 1000000), (mkRat (19419) 31250)), ((mkRat (82697) 500000), (mkRat (615309) 1000000)), ((mkRat (236433) 500000), (mkRat (861709) 1000000)), ((mkRat (113507) 500000), (mkRat (114847) 200000)), ((mkRat (303793) 500000), 1), ((mkRat (7521) 10000), (mkRat (881689) 1000000)), ((mkRat (235391) 500000), (mkRat (440847) 500000)), ((mkRat (867427) 1000000), 1), ((mkRat (64041) 200000), (mkRat (814889) 1000000)), ((mkRat (724621) 1000000), (mkRat (219529) 250000))]

def bittt_node_rmmppppmpmEndFacts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmmppppmpmEndSignData1 : List SignStep := (bittt_node_rmmppppmpmEnd.signs.drop 0).take 8
def bittt_node_rmmppppmpmEndFacts1 : List SFact := bittt_node_rmmppppmpmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpmEndFacts0
theorem bittt_node_rmmppppmpmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmpmEndInput bittt_node_rmmppppmpmEndFacts0 bittt_node_rmmppppmpmEndSignData1 = some bittt_node_rmmppppmpmEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmpmEndSignData2 : List SignStep := (bittt_node_rmmppppmpmEnd.signs.drop 8).take 8
def bittt_node_rmmppppmpmEndFacts2 : List SFact := bittt_node_rmmppppmpmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpmEndFacts1
theorem bittt_node_rmmppppmpmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmpmEndInput bittt_node_rmmppppmpmEndFacts1 bittt_node_rmmppppmpmEndSignData2 = some bittt_node_rmmppppmpmEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmpmEndSignData3 : List SignStep := (bittt_node_rmmppppmpmEnd.signs.drop 16).take 8
def bittt_node_rmmppppmpmEndFacts3 : List SFact := bittt_node_rmmppppmpmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpmEndFacts2
theorem bittt_node_rmmppppmpmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmpmEndInput bittt_node_rmmppppmpmEndFacts2 bittt_node_rmmppppmpmEndSignData3 = some bittt_node_rmmppppmpmEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmpmEndSignData4 : List SignStep := (bittt_node_rmmppppmpmEnd.signs.drop 24).take 8
def bittt_node_rmmppppmpmEndFacts4 : List SFact := bittt_node_rmmppppmpmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpmEndFacts3
theorem bittt_node_rmmppppmpmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmpmEndInput bittt_node_rmmppppmpmEndFacts3 bittt_node_rmmppppmpmEndSignData4 = some bittt_node_rmmppppmpmEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmpmEndSignData5 : List SignStep := (bittt_node_rmmppppmpmEnd.signs.drop 32).take 7
def bittt_node_rmmppppmpmEndFacts5 : List SFact := bittt_node_rmmppppmpmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpmEndFacts4
theorem bittt_node_rmmppppmpmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmpmEndInput bittt_node_rmmppppmpmEndFacts4 bittt_node_rmmppppmpmEndSignData5 = some bittt_node_rmmppppmpmEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmpmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmpmEndInput bittt_node_rmmppppmpmEndFacts0 bittt_node_rmmppppmpmEnd.signs = some bittt_node_rmmppppmpmEndFacts5 := by
  let chunks := bittt_node_rmmppppmpmEndSignData1 ++ (bittt_node_rmmppppmpmEndSignData2 ++ (bittt_node_rmmppppmpmEndSignData3 ++ (bittt_node_rmmppppmpmEndSignData4 ++ (bittt_node_rmmppppmpmEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmpmEndInput bittt_node_rmmppppmpmEndFacts0 steps = some bittt_node_rmmppppmpmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmpmEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmpmEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmpmEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmpmEndSigns4_checked (bittt_node_rmmppppmpmEndSigns5_checked)))))

theorem bittt_node_rmmppppmpmEnd_checked : bittt_node_rmmppppmpmEnd.check .bittt bittt_node_rmmppppmpmEndInput (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmmppppmpmEndSigns_checked
  decide +kernel

def bittt_node_rmmppppmpm : Branch :=
  .geometry bittt_node_rmmppppmpmEnd

theorem bittt_node_rmmppppmpm_checked : bittt_node_rmmppppmpm.check .bittt [((mkRat (77999) 200000), (mkRat (183447) 200000)), ((mkRat (77999) 200000), (mkRat (183447) 200000)), ((mkRat (95631) 1000000), (mkRat (6179) 20000)), ((mkRat (95631) 1000000), (mkRat (400683) 1000000)), ((mkRat (219447) 1000000), (mkRat (19419) 31250)), ((mkRat (82697) 500000), (mkRat (615309) 1000000)), ((mkRat (236433) 500000), (mkRat (861709) 1000000)), ((mkRat (113507) 500000), (mkRat (114847) 200000)), ((mkRat (303793) 500000), 1), ((mkRat (7521) 10000), (mkRat (881689) 1000000)), ((mkRat (235391) 500000), (mkRat (440847) 500000)), ((mkRat (867427) 1000000), 1), ((mkRat (64041) 200000), (mkRat (814889) 1000000)), ((mkRat (724621) 1000000), (mkRat (219529) 250000))] (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  change bittt_node_rmmppppmpmEnd.check .bittt bittt_node_rmmppppmpmEndInput (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true
  rw [bittt_node_rmmppppmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
