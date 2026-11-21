module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmmpEnd : GeometricLeaf :=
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
    .support ⟨(0, 2, 8), [], 7, ((2, 7, 8), true)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .capacity ⟨(0, 4, 9), [6], 8, ((0, 8, 9), true)⟩ false ((mkRat (78889992371) 125000000000)),
    .quadrilateral ⟨(0, 7, 4, 1), [6, 8], 9, ((0, 7, 9), false), ((mkRat (98612401) 97656250))⟩],
   .plucker ⟨0, 1, 7, 8, 9⟩⟩

def mmpm_node_rmmmpEndInput : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]

def mmpm_node_rmmmpEndFacts0 : List SFact := (Bracket.fact (0, 7, 8) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))

def mmpm_node_rmmmpEndSignData1 : List SignStep := (mmpm_node_rmmmpEnd.signs.drop 0).take 8
def mmpm_node_rmmmpEndFacts1 : List SFact := mmpm_node_rmmmpEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmpEndFacts0
theorem mmpm_node_rmmmpEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmmpEndInput mmpm_node_rmmmpEndFacts0 mmpm_node_rmmmpEndSignData1 = some mmpm_node_rmmmpEndFacts1 := by
  decide +kernel

def mmpm_node_rmmmpEndSignData2 : List SignStep := (mmpm_node_rmmmpEnd.signs.drop 8).take 8
def mmpm_node_rmmmpEndFacts2 : List SFact := mmpm_node_rmmmpEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmpEndFacts1
theorem mmpm_node_rmmmpEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmmpEndInput mmpm_node_rmmmpEndFacts1 mmpm_node_rmmmpEndSignData2 = some mmpm_node_rmmmpEndFacts2 := by
  decide +kernel

def mmpm_node_rmmmpEndSignData3 : List SignStep := (mmpm_node_rmmmpEnd.signs.drop 16).take 6
def mmpm_node_rmmmpEndFacts3 : List SFact := mmpm_node_rmmmpEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmpEndFacts2
theorem mmpm_node_rmmmpEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmmpEndInput mmpm_node_rmmmpEndFacts2 mmpm_node_rmmmpEndSignData3 = some mmpm_node_rmmmpEndFacts3 := by
  decide +kernel

theorem mmpm_node_rmmmpEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmmpEndInput mmpm_node_rmmmpEndFacts0 mmpm_node_rmmmpEnd.signs = some mmpm_node_rmmmpEndFacts3 := by
  let chunks := mmpm_node_rmmmpEndSignData1 ++ (mmpm_node_rmmmpEndSignData2 ++ (mmpm_node_rmmmpEndSignData3))
  have hSteps : chunks = mmpm_node_rmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmpEndInput mmpm_node_rmmmpEndFacts0 steps = some mmpm_node_rmmmpEndFacts3)
    hSteps (replaySigns_compose mmpm_node_rmmmpEndSigns1_checked (replaySigns_compose mmpm_node_rmmmpEndSigns2_checked (mmpm_node_rmmmpEndSigns3_checked)))

theorem mmpm_node_rmmmpEnd_checked : mmpm_node_rmmmpEnd.check .mmpm mmpm_node_rmmmpEndInput (Bracket.fact (0, 7, 8) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))) = true := by
  apply GeometricLeaf.check_of_parts mmpm_node_rmmmpEndSigns_checked
  decide +kernel

def mmpm_node_rmmmp : Branch :=
  .geometry mmpm_node_rmmmpEnd

theorem mmpm_node_rmmmp_checked : mmpm_node_rmmmp.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))] (Bracket.fact (0, 7, 8) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))) = true := by
  change mmpm_node_rmmmpEnd.check .mmpm mmpm_node_rmmmpEndInput (Bracket.fact (0, 7, 8) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))) = true
  rw [mmpm_node_rmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
