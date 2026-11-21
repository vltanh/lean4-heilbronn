module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmmmpmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmmpmpEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (8555438397) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-37466388879) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-102614486763) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-6584987367) 100000000000)),
    .box (1, 5, 8) true ((mkRat (-8584029811) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-11480058731) 500000000000)),
    .box (2, 4, 9) false ((mkRat (1524631169) 25000000000)),
    .box (2, 5, 7) false ((mkRat (-50193993701) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (462131767) 7812500000)),
    .box (2, 5, 9) false ((mkRat (3739019643) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-2389158471189) 181400000000000)),
    .box (3, 6, 8) false ((mkRat (17198870991) 500000000000)),
    .box (4, 5, 7) true ((mkRat (9487715119) 250000000000)),
    .box (4, 5, 9) true ((mkRat (17412712623) 200000000000)),
    .box (4, 6, 7) true ((mkRat (61134147159) 1000000000000)),
    .box (5, 8, 9) false ((mkRat (8757125911) 100000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 8, ((5, 6, 8), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩],
   .cluster 0 4 7 9 5 6⟩

def bittt_node_rmpppmmmmmpmpEndInput : Box := [((mkRat (393601) 500000), 1), ((mkRat (46171) 125000), (mkRat (481463) 500000)), ((mkRat (4829) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200027) 500000)), ((mkRat (25739) 200000), (mkRat (474353) 1000000)), ((mkRat (95957) 250000), (mkRat (29) 40)), ((mkRat (12783) 40000), (mkRat (322491) 500000)), ((mkRat (115671) 500000), (mkRat (611523) 1000000)), ((mkRat (148281) 200000), 1), ((mkRat (108227) 250000), (mkRat (882071) 1000000)), ((mkRat (61097) 125000), (mkRat (176321) 200000)), ((mkRat (148241) 200000), 1), ((mkRat (144697) 200000), (mkRat (881603) 1000000)), ((mkRat (63409) 200000), (mkRat (391231) 500000))]

def bittt_node_rmpppmmmmmpmpEndFacts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmpppmmmmmpmpEndSignData1 : List SignStep := (bittt_node_rmpppmmmmmpmpEnd.signs.drop 0).take 8
def bittt_node_rmpppmmmmmpmpEndFacts1 : List SFact := bittt_node_rmpppmmmmmpmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmpEndFacts0
theorem bittt_node_rmpppmmmmmpmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmpEndInput bittt_node_rmpppmmmmmpmpEndFacts0 bittt_node_rmpppmmmmmpmpEndSignData1 = some bittt_node_rmpppmmmmmpmpEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmpEndSignData2 : List SignStep := (bittt_node_rmpppmmmmmpmpEnd.signs.drop 8).take 8
def bittt_node_rmpppmmmmmpmpEndFacts2 : List SFact := bittt_node_rmpppmmmmmpmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmpEndFacts1
theorem bittt_node_rmpppmmmmmpmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmpEndInput bittt_node_rmpppmmmmmpmpEndFacts1 bittt_node_rmpppmmmmmpmpEndSignData2 = some bittt_node_rmpppmmmmmpmpEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmpEndSignData3 : List SignStep := (bittt_node_rmpppmmmmmpmpEnd.signs.drop 16).take 8
def bittt_node_rmpppmmmmmpmpEndFacts3 : List SFact := bittt_node_rmpppmmmmmpmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmpEndFacts2
theorem bittt_node_rmpppmmmmmpmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmpEndInput bittt_node_rmpppmmmmmpmpEndFacts2 bittt_node_rmpppmmmmmpmpEndSignData3 = some bittt_node_rmpppmmmmmpmpEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmpEndSignData4 : List SignStep := (bittt_node_rmpppmmmmmpmpEnd.signs.drop 24).take 7
def bittt_node_rmpppmmmmmpmpEndFacts4 : List SFact := bittt_node_rmpppmmmmmpmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmpEndFacts3
theorem bittt_node_rmpppmmmmmpmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmpEndInput bittt_node_rmpppmmmmmpmpEndFacts3 bittt_node_rmpppmmmmmpmpEndSignData4 = some bittt_node_rmpppmmmmmpmpEndFacts4 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmpEndInput bittt_node_rmpppmmmmmpmpEndFacts0 bittt_node_rmpppmmmmmpmpEnd.signs = some bittt_node_rmpppmmmmmpmpEndFacts4 := by
  let chunks := bittt_node_rmpppmmmmmpmpEndSignData1 ++ (bittt_node_rmpppmmmmmpmpEndSignData2 ++ (bittt_node_rmpppmmmmmpmpEndSignData3 ++ (bittt_node_rmpppmmmmmpmpEndSignData4)))
  have hSteps : chunks = bittt_node_rmpppmmmmmpmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmmpmpEndInput bittt_node_rmpppmmmmmpmpEndFacts0 steps = some bittt_node_rmpppmmmmmpmpEndFacts4)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmmpmpEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmmmmpmpEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmmmmpmpEndSigns3_checked (bittt_node_rmpppmmmmmpmpEndSigns4_checked))))

theorem bittt_node_rmpppmmmmmpmpEnd_checked : bittt_node_rmpppmmmmmpmpEnd.check .bittt bittt_node_rmpppmmmmmpmpEndInput (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmpppmmmmmpmpEndSigns_checked
  decide +kernel

def bittt_node_rmpppmmmmmpmp : Branch :=
  .geometry bittt_node_rmpppmmmmmpmpEnd

theorem bittt_node_rmpppmmmmmpmp_checked : bittt_node_rmpppmmmmmpmp.check .bittt [((mkRat (393601) 500000), 1), ((mkRat (46171) 125000), (mkRat (481463) 500000)), ((mkRat (4829) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200027) 500000)), ((mkRat (25739) 200000), (mkRat (474353) 1000000)), ((mkRat (95957) 250000), (mkRat (29) 40)), ((mkRat (12783) 40000), (mkRat (322491) 500000)), ((mkRat (115671) 500000), (mkRat (611523) 1000000)), ((mkRat (148281) 200000), 1), ((mkRat (108227) 250000), (mkRat (882071) 1000000)), ((mkRat (61097) 125000), (mkRat (176321) 200000)), ((mkRat (148241) 200000), 1), ((mkRat (144697) 200000), (mkRat (881603) 1000000)), ((mkRat (63409) 200000), (mkRat (391231) 500000))] (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  change bittt_node_rmpppmmmmmpmpEnd.check .bittt bittt_node_rmpppmmmmmpmpEndInput (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true
  rw [bittt_node_rmpppmmmmmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
