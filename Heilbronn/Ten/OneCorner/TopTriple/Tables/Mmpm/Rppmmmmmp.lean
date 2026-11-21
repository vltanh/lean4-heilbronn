module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppmmmmmp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rppmmmmmpEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (14444840427) 200000000000)),
    .box (0, 3, 8) true ((mkRat (-17946692657) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-2919381043) 6250000000)),
    .box (0, 4, 6) false ((mkRat (-12153139017) 100000000000)),
    .box (0, 4, 8) false ((mkRat (-93104330639) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-9659480479) 50000000000)),
    .box (0, 8, 9) true ((mkRat (41122437247) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-80044105419) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-9266006637) 100000000000)),
    .box (1, 3, 9) true ((mkRat (1334090339) 62500000000)),
    .box (1, 6, 7) true ((mkRat (1540836123) 100000000000)),
    .box (1, 7, 8) false ((mkRat (-16299801069) 1000000000000)),
    .box (2, 4, 8) false ((mkRat (1995394169) 62500000000)),
    .box (2, 4, 9) false ((mkRat (580818103) 6250000000)),
    .box (2, 7, 9) true ((mkRat (-936967297) 100000000000)),
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .capacity ⟨(2, 3, 8), [6], 9, ((2, 8, 9), true)⟩ true ((mkRat (190627460251) 500000000000)),
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (98612401) 97656250))⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨2, 0, 6, 7, 8⟩ ((2, 7, 8), true),
    .plucker ⟨2, 0, 6, 8, 9⟩ ((2, 6, 9), true),
    .plucker ⟨6, 0, 2, 7, 8⟩ ((6, 7, 8), true),
    .plucker ⟨6, 0, 2, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   .cluster 1 7 2 6 8 9⟩

def mmpm_node_rppmmmmmpEndInput : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24387) 100000), (mkRat (834417) 1000000)), ((mkRat (23547) 200000), (mkRat (268693) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (620539) 1000000), (mkRat (448253) 500000)), ((mkRat (383561) 1000000), (mkRat (680931) 1000000)), ((mkRat (393791) 1000000), (mkRat (21547) 31250)), ((mkRat (62407) 100000), (mkRat (220291) 250000))]

def mmpm_node_rppmmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))))

def mmpm_node_rppmmmmmpEndSignData1 : List SignStep := (mmpm_node_rppmmmmmpEnd.signs.drop 0).take 8
def mmpm_node_rppmmmmmpEndFacts1 : List SFact := mmpm_node_rppmmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmpEndFacts0
theorem mmpm_node_rppmmmmmpEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmpEndInput mmpm_node_rppmmmmmpEndFacts0 mmpm_node_rppmmmmmpEndSignData1 = some mmpm_node_rppmmmmmpEndFacts1 := by
  decide +kernel

def mmpm_node_rppmmmmmpEndSignData2 : List SignStep := (mmpm_node_rppmmmmmpEnd.signs.drop 8).take 8
def mmpm_node_rppmmmmmpEndFacts2 : List SFact := mmpm_node_rppmmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmpEndFacts1
theorem mmpm_node_rppmmmmmpEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmpEndInput mmpm_node_rppmmmmmpEndFacts1 mmpm_node_rppmmmmmpEndSignData2 = some mmpm_node_rppmmmmmpEndFacts2 := by
  decide +kernel

def mmpm_node_rppmmmmmpEndSignData3 : List SignStep := (mmpm_node_rppmmmmmpEnd.signs.drop 16).take 8
def mmpm_node_rppmmmmmpEndFacts3 : List SFact := mmpm_node_rppmmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmpEndFacts2
theorem mmpm_node_rppmmmmmpEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmpEndInput mmpm_node_rppmmmmmpEndFacts2 mmpm_node_rppmmmmmpEndSignData3 = some mmpm_node_rppmmmmmpEndFacts3 := by
  decide +kernel

def mmpm_node_rppmmmmmpEndSignData4 : List SignStep := (mmpm_node_rppmmmmmpEnd.signs.drop 24).take 7
def mmpm_node_rppmmmmmpEndFacts4 : List SFact := mmpm_node_rppmmmmmpEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmpEndFacts3
theorem mmpm_node_rppmmmmmpEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmpEndInput mmpm_node_rppmmmmmpEndFacts3 mmpm_node_rppmmmmmpEndSignData4 = some mmpm_node_rppmmmmmpEndFacts4 := by
  decide +kernel

theorem mmpm_node_rppmmmmmpEndSigns_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmpEndInput mmpm_node_rppmmmmmpEndFacts0 mmpm_node_rppmmmmmpEnd.signs = some mmpm_node_rppmmmmmpEndFacts4 := by
  let chunks := mmpm_node_rppmmmmmpEndSignData1 ++ (mmpm_node_rppmmmmmpEndSignData2 ++ (mmpm_node_rppmmmmmpEndSignData3 ++ (mmpm_node_rppmmmmmpEndSignData4)))
  have hSteps : chunks = mmpm_node_rppmmmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmmmmmpEndInput mmpm_node_rppmmmmmpEndFacts0 steps = some mmpm_node_rppmmmmmpEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rppmmmmmpEndSigns1_checked (replaySigns_compose mmpm_node_rppmmmmmpEndSigns2_checked (replaySigns_compose mmpm_node_rppmmmmmpEndSigns3_checked (mmpm_node_rppmmmmmpEndSigns4_checked))))

theorem mmpm_node_rppmmmmmpEnd_checked : mmpm_node_rppmmmmmpEnd.check .mmpm mmpm_node_rppmmmmmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) = true := by
  apply GeometricLeaf.check_of_parts mmpm_node_rppmmmmmpEndSigns_checked
  decide +kernel

def mmpm_node_rppmmmmmp : Branch :=
  .geometry mmpm_node_rppmmmmmpEnd

theorem mmpm_node_rppmmmmmp_checked : mmpm_node_rppmmmmmp.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24387) 100000), (mkRat (834417) 1000000)), ((mkRat (23547) 200000), (mkRat (268693) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (620539) 1000000), (mkRat (448253) 500000)), ((mkRat (383561) 1000000), (mkRat (680931) 1000000)), ((mkRat (393791) 1000000), (mkRat (21547) 31250)), ((mkRat (62407) 100000), (mkRat (220291) 250000))] (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) = true := by
  change mmpm_node_rppmmmmmpEnd.check .mmpm mmpm_node_rppmmmmmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) = true
  rw [mmpm_node_rppmmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
