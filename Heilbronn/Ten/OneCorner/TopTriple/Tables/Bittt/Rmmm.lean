module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (16795979453) 226750000000)),
    .box (0, 4, 9) false ((mkRat (3360340687) 45350000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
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
    .plucker ⟨4, 1, 2, 5, 6⟩ ((2, 4, 6), true),
    .plucker ⟨5, 0, 1, 3, 6⟩ ((0, 3, 5), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((0, 4, 5), true),
    .plucker ⟨5, 0, 1, 4, 7⟩ ((0, 5, 7), false),
    .plucker ⟨5, 0, 1, 4, 8⟩ ((0, 5, 8), false),
    .plucker ⟨5, 0, 1, 4, 9⟩ ((0, 5, 9), false),
    .plucker ⟨5, 0, 4, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false),
    .plucker ⟨6, 0, 1, 4, 5⟩ ((0, 4, 6), true),
    .plucker ⟨6, 0, 2, 3, 4⟩ ((0, 3, 6), true),
    .plucker ⟨6, 0, 3, 4, 7⟩ ((0, 6, 7), false),
    .plucker ⟨6, 0, 3, 4, 8⟩ ((0, 6, 8), false),
    .plucker ⟨6, 0, 3, 4, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 2, 3, 4, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 4, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 2, 3, 4, 9⟩ ((2, 6, 9), false)],
   .capacity (0, 1, 4) false [5, 6] ((mkRat (91249) 226750))⟩

def bittt_node_rmmmEndInput : Box := [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]

def bittt_node_rmmmEndFacts0 : List SFact := (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))

def bittt_node_rmmmEndSignData1 : List SignStep := (bittt_node_rmmmEnd.signs.drop 0).take 8
def bittt_node_rmmmEndFacts1 : List SFact := bittt_node_rmmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmmEndFacts0
theorem bittt_node_rmmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmmEndInput bittt_node_rmmmEndFacts0 bittt_node_rmmmEndSignData1 = some bittt_node_rmmmEndFacts1 := by
  decide +kernel

def bittt_node_rmmmEndSignData2 : List SignStep := (bittt_node_rmmmEnd.signs.drop 8).take 8
def bittt_node_rmmmEndFacts2 : List SFact := bittt_node_rmmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmmEndFacts1
theorem bittt_node_rmmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmmEndInput bittt_node_rmmmEndFacts1 bittt_node_rmmmEndSignData2 = some bittt_node_rmmmEndFacts2 := by
  decide +kernel

def bittt_node_rmmmEndSignData3 : List SignStep := (bittt_node_rmmmEnd.signs.drop 16).take 8
def bittt_node_rmmmEndFacts3 : List SFact := bittt_node_rmmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmmEndFacts2
theorem bittt_node_rmmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmmEndInput bittt_node_rmmmEndFacts2 bittt_node_rmmmEndSignData3 = some bittt_node_rmmmEndFacts3 := by
  decide +kernel

def bittt_node_rmmmEndSignData4 : List SignStep := (bittt_node_rmmmEnd.signs.drop 24).take 8
def bittt_node_rmmmEndFacts4 : List SFact := bittt_node_rmmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmmEndFacts3
theorem bittt_node_rmmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmmEndInput bittt_node_rmmmEndFacts3 bittt_node_rmmmEndSignData4 = some bittt_node_rmmmEndFacts4 := by
  decide +kernel

def bittt_node_rmmmEndSignData5 : List SignStep := (bittt_node_rmmmEnd.signs.drop 32).take 8
def bittt_node_rmmmEndFacts5 : List SFact := bittt_node_rmmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmmEndFacts4
theorem bittt_node_rmmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmmEndInput bittt_node_rmmmEndFacts4 bittt_node_rmmmEndSignData5 = some bittt_node_rmmmEndFacts5 := by
  decide +kernel

def bittt_node_rmmmEndSignData6 : List SignStep := (bittt_node_rmmmEnd.signs.drop 40).take 1
def bittt_node_rmmmEndFacts6 : List SFact := bittt_node_rmmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmmEndFacts5
theorem bittt_node_rmmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rmmmEndInput bittt_node_rmmmEndFacts5 bittt_node_rmmmEndSignData6 = some bittt_node_rmmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rmmmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmmEndInput bittt_node_rmmmEndFacts0 bittt_node_rmmmEnd.signs = some bittt_node_rmmmEndFacts6 := by
  let chunks := bittt_node_rmmmEndSignData1 ++ (bittt_node_rmmmEndSignData2 ++ (bittt_node_rmmmEndSignData3 ++ (bittt_node_rmmmEndSignData4 ++ (bittt_node_rmmmEndSignData5 ++ (bittt_node_rmmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmmEndInput bittt_node_rmmmEndFacts0 steps = some bittt_node_rmmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmmmEndSigns1_checked (replaySigns_compose bittt_node_rmmmEndSigns2_checked (replaySigns_compose bittt_node_rmmmEndSigns3_checked (replaySigns_compose bittt_node_rmmmEndSigns4_checked (replaySigns_compose bittt_node_rmmmEndSigns5_checked (bittt_node_rmmmEndSigns6_checked))))))

theorem bittt_node_rmmmEnd_checked : bittt_node_rmmmEnd.check .bittt bittt_node_rmmmEndInput (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmmmEndSigns_checked
  decide +kernel

def bittt_node_rmmm : Branch :=
  .geometry bittt_node_rmmmEnd

theorem bittt_node_rmmm_checked : bittt_node_rmmm.check .bittt [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))] (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))) = true := by
  change bittt_node_rmmmEnd.check .bittt bittt_node_rmmmEndInput (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))) = true
  rw [bittt_node_rmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
