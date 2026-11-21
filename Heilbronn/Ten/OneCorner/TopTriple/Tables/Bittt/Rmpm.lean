module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (16795979453) 226750000000)),
    .box (0, 4, 9) false ((mkRat (3360340687) 45350000000)),
    .support ⟨(0, 1, 5), [], 3, ((1, 3, 5), false)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 5), [], 3, ((3, 4, 5), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 4, 5), [], 0, ((0, 4, 5), false)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 0, ((0, 5, 7), true)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 2, 3), [5], 6, ((0, 3, 6), true)⟩ true ((mkRat (91249) 226750))],
   .plucker ⟨0, 1, 3, 5, 6⟩⟩

def bittt_node_rmpmEndInput : Box := [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]

def bittt_node_rmpmEndFacts0 : List SFact := (Bracket.fact (0, 3, 5) false :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))

def bittt_node_rmpmEndSignData1 : List SignStep := (bittt_node_rmpmEnd.signs.drop 0).take 8
def bittt_node_rmpmEndFacts1 : List SFact := bittt_node_rmpmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpmEndFacts0
theorem bittt_node_rmpmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpmEndInput bittt_node_rmpmEndFacts0 bittt_node_rmpmEndSignData1 = some bittt_node_rmpmEndFacts1 := by
  decide +kernel

def bittt_node_rmpmEndSignData2 : List SignStep := (bittt_node_rmpmEnd.signs.drop 8).take 8
def bittt_node_rmpmEndFacts2 : List SFact := bittt_node_rmpmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpmEndFacts1
theorem bittt_node_rmpmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpmEndInput bittt_node_rmpmEndFacts1 bittt_node_rmpmEndSignData2 = some bittt_node_rmpmEndFacts2 := by
  decide +kernel

def bittt_node_rmpmEndSignData3 : List SignStep := (bittt_node_rmpmEnd.signs.drop 16).take 8
def bittt_node_rmpmEndFacts3 : List SFact := bittt_node_rmpmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpmEndFacts2
theorem bittt_node_rmpmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpmEndInput bittt_node_rmpmEndFacts2 bittt_node_rmpmEndSignData3 = some bittt_node_rmpmEndFacts3 := by
  decide +kernel

def bittt_node_rmpmEndSignData4 : List SignStep := (bittt_node_rmpmEnd.signs.drop 24).take 5
def bittt_node_rmpmEndFacts4 : List SFact := bittt_node_rmpmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpmEndFacts3
theorem bittt_node_rmpmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpmEndInput bittt_node_rmpmEndFacts3 bittt_node_rmpmEndSignData4 = some bittt_node_rmpmEndFacts4 := by
  decide +kernel

theorem bittt_node_rmpmEndSigns_checked :
    replaySigns .bittt bittt_node_rmpmEndInput bittt_node_rmpmEndFacts0 bittt_node_rmpmEnd.signs = some bittt_node_rmpmEndFacts4 := by
  let chunks := bittt_node_rmpmEndSignData1 ++ (bittt_node_rmpmEndSignData2 ++ (bittt_node_rmpmEndSignData3 ++ (bittt_node_rmpmEndSignData4)))
  have hSteps : chunks = bittt_node_rmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpmEndInput bittt_node_rmpmEndFacts0 steps = some bittt_node_rmpmEndFacts4)
    hSteps (replaySigns_compose bittt_node_rmpmEndSigns1_checked (replaySigns_compose bittt_node_rmpmEndSigns2_checked (replaySigns_compose bittt_node_rmpmEndSigns3_checked (bittt_node_rmpmEndSigns4_checked))))

theorem bittt_node_rmpmEnd_checked : bittt_node_rmpmEnd.check .bittt bittt_node_rmpmEndInput (Bracket.fact (0, 3, 5) false :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmpmEndSigns_checked
  decide +kernel

def bittt_node_rmpm : Branch :=
  .geometry bittt_node_rmpmEnd

theorem bittt_node_rmpm_checked : bittt_node_rmpm.check .bittt [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))] (Bracket.fact (0, 3, 5) false :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))) = true := by
  change bittt_node_rmpmEnd.check .bittt bittt_node_rmpmEndInput (Bracket.fact (0, 3, 5) false :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))) = true
  rw [bittt_node_rmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
