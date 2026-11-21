module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmppEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (16795979453) 226750000000)),
    .box (0, 4, 9) false ((mkRat (3360340687) 45350000000)),
    .support ⟨(0, 2, 5), [], 4, ((2, 4, 5), true)⟩ 8 4 true,
    .support ⟨(0, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 0, ((0, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 0, ((0, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 1, 4), [5], 6, ((0, 4, 6), false)⟩ false ((mkRat (91249) 226750)),
    .plucker ⟨0, 1, 3, 5, 6⟩ ((0, 3, 6), true)],
   .plucker ⟨0, 1, 4, 5, 6⟩⟩

def bittt_node_rpmmppEndInput : Box := [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]

def bittt_node_rpmmppEndFacts0 : List SFact := (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))

def bittt_node_rpmmppEndSignData1 : List SignStep := (bittt_node_rpmmppEnd.signs.drop 0).take 8
def bittt_node_rpmmppEndFacts1 : List SFact := bittt_node_rpmmppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmppEndFacts0
theorem bittt_node_rpmmppEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmmppEndInput bittt_node_rpmmppEndFacts0 bittt_node_rpmmppEndSignData1 = some bittt_node_rpmmppEndFacts1 := by
  decide +kernel

def bittt_node_rpmmppEndSignData2 : List SignStep := (bittt_node_rpmmppEnd.signs.drop 8).take 8
def bittt_node_rpmmppEndFacts2 : List SFact := bittt_node_rpmmppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmppEndFacts1
theorem bittt_node_rpmmppEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmmppEndInput bittt_node_rpmmppEndFacts1 bittt_node_rpmmppEndSignData2 = some bittt_node_rpmmppEndFacts2 := by
  decide +kernel

def bittt_node_rpmmppEndSignData3 : List SignStep := (bittt_node_rpmmppEnd.signs.drop 16).take 8
def bittt_node_rpmmppEndFacts3 : List SFact := bittt_node_rpmmppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmppEndFacts2
theorem bittt_node_rpmmppEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmmppEndInput bittt_node_rpmmppEndFacts2 bittt_node_rpmmppEndSignData3 = some bittt_node_rpmmppEndFacts3 := by
  decide +kernel

def bittt_node_rpmmppEndSignData4 : List SignStep := (bittt_node_rpmmppEnd.signs.drop 24).take 5
def bittt_node_rpmmppEndFacts4 : List SFact := bittt_node_rpmmppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmppEndFacts3
theorem bittt_node_rpmmppEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmmppEndInput bittt_node_rpmmppEndFacts3 bittt_node_rpmmppEndSignData4 = some bittt_node_rpmmppEndFacts4 := by
  decide +kernel

theorem bittt_node_rpmmppEndSigns_checked :
    replaySigns .bittt bittt_node_rpmmppEndInput bittt_node_rpmmppEndFacts0 bittt_node_rpmmppEnd.signs = some bittt_node_rpmmppEndFacts4 := by
  let chunks := bittt_node_rpmmppEndSignData1 ++ (bittt_node_rpmmppEndSignData2 ++ (bittt_node_rpmmppEndSignData3 ++ (bittt_node_rpmmppEndSignData4)))
  have hSteps : chunks = bittt_node_rpmmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmppEndInput bittt_node_rpmmppEndFacts0 steps = some bittt_node_rpmmppEndFacts4)
    hSteps (replaySigns_compose bittt_node_rpmmppEndSigns1_checked (replaySigns_compose bittt_node_rpmmppEndSigns2_checked (replaySigns_compose bittt_node_rpmmppEndSigns3_checked (bittt_node_rpmmppEndSigns4_checked))))

theorem bittt_node_rpmmppEnd_checked : bittt_node_rpmmppEnd.check .bittt bittt_node_rpmmppEndInput (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rpmmppEndSigns_checked
  decide +kernel

def bittt_node_rpmmpp : Branch :=
  .geometry bittt_node_rpmmppEnd

theorem bittt_node_rpmmpp_checked : bittt_node_rpmmpp.check .bittt [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))] (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true := by
  change bittt_node_rpmmppEnd.check .bittt bittt_node_rpmmppEndInput (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true
  rw [bittt_node_rpmmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
