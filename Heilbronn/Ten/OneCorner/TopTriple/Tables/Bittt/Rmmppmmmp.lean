module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppmmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppmmmpEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (21499) 250000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), true),
    .plucker ⟨5, 0, 1, 3, 6⟩ ((0, 3, 5), true),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((0, 5, 7), false),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((0, 5, 9), false),
    .plucker ⟨5, 0, 1, 8, 9⟩ ((5, 8, 9), false),
    .plucker ⟨6, 0, 1, 4, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 0, 2, 3, 5⟩ ((0, 3, 6), true),
    .plucker ⟨6, 0, 3, 5, 7⟩ ((0, 6, 7), false),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 0, 3, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 3, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false)],
   .cluster 3 8 0 5 6 9⟩

def bittt_node_rmmppmmmpEndInput : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmppmmmpEndFacts0 : List SFact := (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmppmmmpEndSignData1 : List SignStep := (bittt_node_rmmppmmmpEnd.signs.drop 0).take 8
def bittt_node_rmmppmmmpEndFacts1 : List SFact := bittt_node_rmmppmmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmpEndFacts0
theorem bittt_node_rmmppmmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppmmmpEndInput bittt_node_rmmppmmmpEndFacts0 bittt_node_rmmppmmmpEndSignData1 = some bittt_node_rmmppmmmpEndFacts1 := by
  decide +kernel

def bittt_node_rmmppmmmpEndSignData2 : List SignStep := (bittt_node_rmmppmmmpEnd.signs.drop 8).take 8
def bittt_node_rmmppmmmpEndFacts2 : List SFact := bittt_node_rmmppmmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmpEndFacts1
theorem bittt_node_rmmppmmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppmmmpEndInput bittt_node_rmmppmmmpEndFacts1 bittt_node_rmmppmmmpEndSignData2 = some bittt_node_rmmppmmmpEndFacts2 := by
  decide +kernel

def bittt_node_rmmppmmmpEndSignData3 : List SignStep := (bittt_node_rmmppmmmpEnd.signs.drop 16).take 8
def bittt_node_rmmppmmmpEndFacts3 : List SFact := bittt_node_rmmppmmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmpEndFacts2
theorem bittt_node_rmmppmmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppmmmpEndInput bittt_node_rmmppmmmpEndFacts2 bittt_node_rmmppmmmpEndSignData3 = some bittt_node_rmmppmmmpEndFacts3 := by
  decide +kernel

def bittt_node_rmmppmmmpEndSignData4 : List SignStep := (bittt_node_rmmppmmmpEnd.signs.drop 24).take 8
def bittt_node_rmmppmmmpEndFacts4 : List SFact := bittt_node_rmmppmmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmpEndFacts3
theorem bittt_node_rmmppmmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppmmmpEndInput bittt_node_rmmppmmmpEndFacts3 bittt_node_rmmppmmmpEndSignData4 = some bittt_node_rmmppmmmpEndFacts4 := by
  decide +kernel

def bittt_node_rmmppmmmpEndSignData5 : List SignStep := (bittt_node_rmmppmmmpEnd.signs.drop 32).take 7
def bittt_node_rmmppmmmpEndFacts5 : List SFact := bittt_node_rmmppmmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmpEndFacts4
theorem bittt_node_rmmppmmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppmmmpEndInput bittt_node_rmmppmmmpEndFacts4 bittt_node_rmmppmmmpEndSignData5 = some bittt_node_rmmppmmmpEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppmmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppmmmpEndInput bittt_node_rmmppmmmpEndFacts0 bittt_node_rmmppmmmpEnd.signs = some bittt_node_rmmppmmmpEndFacts5 := by
  let chunks := bittt_node_rmmppmmmpEndSignData1 ++ (bittt_node_rmmppmmmpEndSignData2 ++ (bittt_node_rmmppmmmpEndSignData3 ++ (bittt_node_rmmppmmmpEndSignData4 ++ (bittt_node_rmmppmmmpEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmmmpEndInput bittt_node_rmmppmmmpEndFacts0 steps = some bittt_node_rmmppmmmpEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppmmmpEndSigns1_checked (replaySigns_compose bittt_node_rmmppmmmpEndSigns2_checked (replaySigns_compose bittt_node_rmmppmmmpEndSigns3_checked (replaySigns_compose bittt_node_rmmppmmmpEndSigns4_checked (bittt_node_rmmppmmmpEndSigns5_checked)))))

theorem bittt_node_rmmppmmmpEnd_checked : bittt_node_rmmppmmmpEnd.check .bittt bittt_node_rmmppmmmpEndInput (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmmppmmmpEndSigns_checked
  decide +kernel

def bittt_node_rmmppmmmp : Branch :=
  .geometry bittt_node_rmmppmmmpEnd

theorem bittt_node_rmmppmmmp_checked : bittt_node_rmmppmmmp.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  change bittt_node_rmmppmmmpEnd.check .bittt bittt_node_rmmppmmmpEndInput (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true
  rw [bittt_node_rmmppmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
