module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmppmppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmppmppmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (21499) 250000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((0, 4, 5), false),
    .plucker ⟨5, 0, 1, 6, 8⟩ ((0, 5, 8), true),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((0, 5, 9), true),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((5, 7, 9), true),
    .plucker ⟨6, 0, 1, 4, 5⟩ ((0, 4, 6), false),
    .plucker ⟨6, 0, 2, 3, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 0, 3, 5, 8⟩ ((0, 6, 8), true),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), true),
    .plucker ⟨6, 0, 3, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 3, 5, 9⟩ ((0, 7, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true)],
   .cluster 4 7 0 5 6 9⟩

def bittt_node_rpmppmppmEndInput : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rpmppmppmEndFacts0 : List SFact := (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmppmppmEndSignData1 : List SignStep := (bittt_node_rpmppmppmEnd.signs.drop 0).take 8
def bittt_node_rpmppmppmEndFacts1 : List SFact := bittt_node_rpmppmppmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmppmEndFacts0
theorem bittt_node_rpmppmppmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmppmppmEndInput bittt_node_rpmppmppmEndFacts0 bittt_node_rpmppmppmEndSignData1 = some bittt_node_rpmppmppmEndFacts1 := by
  decide +kernel

def bittt_node_rpmppmppmEndSignData2 : List SignStep := (bittt_node_rpmppmppmEnd.signs.drop 8).take 8
def bittt_node_rpmppmppmEndFacts2 : List SFact := bittt_node_rpmppmppmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmppmEndFacts1
theorem bittt_node_rpmppmppmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmppmppmEndInput bittt_node_rpmppmppmEndFacts1 bittt_node_rpmppmppmEndSignData2 = some bittt_node_rpmppmppmEndFacts2 := by
  decide +kernel

def bittt_node_rpmppmppmEndSignData3 : List SignStep := (bittt_node_rpmppmppmEnd.signs.drop 16).take 8
def bittt_node_rpmppmppmEndFacts3 : List SFact := bittt_node_rpmppmppmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmppmEndFacts2
theorem bittt_node_rpmppmppmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmppmppmEndInput bittt_node_rpmppmppmEndFacts2 bittt_node_rpmppmppmEndSignData3 = some bittt_node_rpmppmppmEndFacts3 := by
  decide +kernel

def bittt_node_rpmppmppmEndSignData4 : List SignStep := (bittt_node_rpmppmppmEnd.signs.drop 24).take 8
def bittt_node_rpmppmppmEndFacts4 : List SFact := bittt_node_rpmppmppmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmppmEndFacts3
theorem bittt_node_rpmppmppmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmppmppmEndInput bittt_node_rpmppmppmEndFacts3 bittt_node_rpmppmppmEndSignData4 = some bittt_node_rpmppmppmEndFacts4 := by
  decide +kernel

def bittt_node_rpmppmppmEndSignData5 : List SignStep := (bittt_node_rpmppmppmEnd.signs.drop 32).take 7
def bittt_node_rpmppmppmEndFacts5 : List SFact := bittt_node_rpmppmppmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmppmEndFacts4
theorem bittt_node_rpmppmppmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmppmppmEndInput bittt_node_rpmppmppmEndFacts4 bittt_node_rpmppmppmEndSignData5 = some bittt_node_rpmppmppmEndFacts5 := by
  decide +kernel

theorem bittt_node_rpmppmppmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmppmppmEndInput bittt_node_rpmppmppmEndFacts0 bittt_node_rpmppmppmEnd.signs = some bittt_node_rpmppmppmEndFacts5 := by
  let chunks := bittt_node_rpmppmppmEndSignData1 ++ (bittt_node_rpmppmppmEndSignData2 ++ (bittt_node_rpmppmppmEndSignData3 ++ (bittt_node_rpmppmppmEndSignData4 ++ (bittt_node_rpmppmppmEndSignData5))))
  have hSteps : chunks = bittt_node_rpmppmppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmppmppmEndInput bittt_node_rpmppmppmEndFacts0 steps = some bittt_node_rpmppmppmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rpmppmppmEndSigns1_checked (replaySigns_compose bittt_node_rpmppmppmEndSigns2_checked (replaySigns_compose bittt_node_rpmppmppmEndSigns3_checked (replaySigns_compose bittt_node_rpmppmppmEndSigns4_checked (bittt_node_rpmppmppmEndSigns5_checked)))))

theorem bittt_node_rpmppmppmEnd_checked : bittt_node_rpmppmppmEnd.check .bittt bittt_node_rpmppmppmEndInput (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rpmppmppmEndSigns_checked
  decide +kernel

def bittt_node_rpmppmppm : Branch :=
  .geometry bittt_node_rpmppmppmEnd

theorem bittt_node_rpmppmppm_checked : bittt_node_rpmppmppm.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  change bittt_node_rpmppmppmEnd.check .bittt bittt_node_rpmppmppmEndInput (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true
  rw [bittt_node_rpmppmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
