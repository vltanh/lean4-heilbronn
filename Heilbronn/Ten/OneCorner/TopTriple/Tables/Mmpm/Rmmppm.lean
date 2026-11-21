module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmppmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (9024186031) 100000000000)),
    .box (0, 3, 8) true ((mkRat (-15819592657) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-2616218543) 6250000000)),
    .box (0, 4, 6) false ((mkRat (9023686031) 100000000000)),
    .box (0, 4, 8) false ((mkRat (-2616218543) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-15819592657) 100000000000)),
    .box (1, 2, 8) true ((mkRat (-19310368833) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-19310368833) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (572249491) 6250000000)),
    .box (1, 7, 8) false ((mkRat (3299690539) 250000000000)),
    .box (2, 4, 8) false ((mkRat (572249491) 6250000000)),
    .box (2, 7, 9) true ((mkRat (3299690539) 250000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .capacity ⟨(1, 4, 7), [6], 9, ((1, 7, 9), false)⟩ false ((mkRat (272145920151) 500000000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨1, 0, 6, 7, 8⟩ ((1, 6, 8), false),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), false),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), true)],
   .plucker ⟨6, 0, 1, 3, 9⟩⟩

def mmpm_node_rmmppmEndInput : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]

def mmpm_node_rmmppmEndFacts0 : List SFact := (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))

def mmpm_node_rmmppmEndSignData1 : List SignStep := (mmpm_node_rmmppmEnd.signs.drop 0).take 8
def mmpm_node_rmmppmEndFacts1 : List SFact := mmpm_node_rmmppmEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmppmEndFacts0
theorem mmpm_node_rmmppmEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmppmEndInput mmpm_node_rmmppmEndFacts0 mmpm_node_rmmppmEndSignData1 = some mmpm_node_rmmppmEndFacts1 := by
  decide +kernel

def mmpm_node_rmmppmEndSignData2 : List SignStep := (mmpm_node_rmmppmEnd.signs.drop 8).take 8
def mmpm_node_rmmppmEndFacts2 : List SFact := mmpm_node_rmmppmEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmppmEndFacts1
theorem mmpm_node_rmmppmEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmppmEndInput mmpm_node_rmmppmEndFacts1 mmpm_node_rmmppmEndSignData2 = some mmpm_node_rmmppmEndFacts2 := by
  decide +kernel

def mmpm_node_rmmppmEndSignData3 : List SignStep := (mmpm_node_rmmppmEnd.signs.drop 16).take 8
def mmpm_node_rmmppmEndFacts3 : List SFact := mmpm_node_rmmppmEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmppmEndFacts2
theorem mmpm_node_rmmppmEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmppmEndInput mmpm_node_rmmppmEndFacts2 mmpm_node_rmmppmEndSignData3 = some mmpm_node_rmmppmEndFacts3 := by
  decide +kernel

def mmpm_node_rmmppmEndSignData4 : List SignStep := (mmpm_node_rmmppmEnd.signs.drop 24).take 1
def mmpm_node_rmmppmEndFacts4 : List SFact := mmpm_node_rmmppmEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmppmEndFacts3
theorem mmpm_node_rmmppmEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rmmppmEndInput mmpm_node_rmmppmEndFacts3 mmpm_node_rmmppmEndSignData4 = some mmpm_node_rmmppmEndFacts4 := by
  decide +kernel

theorem mmpm_node_rmmppmEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmppmEndInput mmpm_node_rmmppmEndFacts0 mmpm_node_rmmppmEnd.signs = some mmpm_node_rmmppmEndFacts4 := by
  let chunks := mmpm_node_rmmppmEndSignData1 ++ (mmpm_node_rmmppmEndSignData2 ++ (mmpm_node_rmmppmEndSignData3 ++ (mmpm_node_rmmppmEndSignData4)))
  have hSteps : chunks = mmpm_node_rmmppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmppmEndInput mmpm_node_rmmppmEndFacts0 steps = some mmpm_node_rmmppmEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rmmppmEndSigns1_checked (replaySigns_compose mmpm_node_rmmppmEndSigns2_checked (replaySigns_compose mmpm_node_rmmppmEndSigns3_checked (mmpm_node_rmmppmEndSigns4_checked))))

theorem mmpm_node_rmmppmEnd_checked : mmpm_node_rmmppmEnd.check .mmpm mmpm_node_rmmppmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))) = true := by
  apply GeometricLeaf.check_of_parts mmpm_node_rmmppmEndSigns_checked
  decide +kernel

def mmpm_node_rmmppm : Branch :=
  .geometry mmpm_node_rmmppmEnd

theorem mmpm_node_rmmppm_checked : mmpm_node_rmmppm.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))] (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))) = true := by
  change mmpm_node_rmmppmEnd.check .mmpm mmpm_node_rmmppmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))) = true
  rw [mmpm_node_rmmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
