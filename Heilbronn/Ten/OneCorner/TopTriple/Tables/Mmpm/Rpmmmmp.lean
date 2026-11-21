module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmmmp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rpmmmmpEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-11889439313) 125000000000)),
    .box (0, 3, 8) true ((mkRat (-4769391337) 25000000000)),
    .box (0, 3, 9) true ((mkRat (-3818151639) 7812500000)),
    .box (0, 4, 6) false ((mkRat (-23313257701) 125000000000)),
    .box (0, 4, 8) false ((mkRat (-3334933311) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-107232932361) 500000000000)),
    .box (0, 7, 8) false ((mkRat (52210447481) 1000000000000)),
    .box (0, 8, 9) true ((mkRat (-365045893) 250000000000)),
    .box (1, 2, 8) true ((mkRat (-96180921133) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-72868434133) 500000000000)),
    .box (1, 3, 8) true ((mkRat (56121594973) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-700369711) 200000000000)),
    .box (1, 6, 7) true ((mkRat (4492940127) 250000000000)),
    .box (1, 6, 9) true ((mkRat (26636321213) 500000000000)),
    .box (1, 7, 8) false ((mkRat (-46146597337) 500000000000)),
    .box (2, 4, 8) false ((mkRat (-4725948543) 50000000000)),
    .box (2, 4, 9) false ((mkRat (7178667727) 250000000000)),
    .box (2, 7, 9) true ((mkRat (-3302354913) 62500000000)),
    .box (2, 8, 9) true ((mkRat (31466929319) 500000000000)),
    .box (3, 6, 8) false ((mkRat (8019266773) 125000000000)),
    .box (4, 6, 9) true ((mkRat (5179495289) 62500000000)),
    .box (6, 8, 9) true ((mkRat (3182724781) 62500000000)),
    .support ⟨(1, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(3, 6, 8), [], 4, ((4, 6, 8), true)⟩ 7 4 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .capacity ⟨(2, 3, 7), [6], 8, ((2, 7, 8), true)⟩ true ((mkRat (134152833869) 250000000000)),
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (992172923857) 1000000000000))⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨2, 0, 6, 7, 8⟩ ((2, 6, 8), true),
    .plucker ⟨2, 0, 6, 7, 9⟩ ((2, 6, 9), true)],
   .plucker ⟨6, 0, 1, 2, 8⟩⟩

def mmpm_node_rpmmmmpEndInput : Box := [((mkRat (88807) 200000), (mkRat (912637) 1000000)), ((mkRat (102293) 250000), (mkRat (816409) 1000000)), ((mkRat (113913) 1000000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (108391) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (158543) 500000), (mkRat (653041) 1000000)), ((mkRat (243523) 1000000), (mkRat (150589) 250000)), ((mkRat (2766) 3125), 1), ((mkRat (886657) 1000000), 1), ((mkRat (674567) 1000000), (mkRat (179009) 200000)), ((mkRat (19709) 50000), (mkRat (8129) 12500)), ((mkRat (80931) 200000), (mkRat (41273) 62500)), ((mkRat (159699) 250000), (mkRat (877329) 1000000))]

def mmpm_node_rpmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))

def mmpm_node_rpmmmmpEndSignData1 : List SignStep := (mmpm_node_rpmmmmpEnd.signs.drop 0).take 8
def mmpm_node_rpmmmmpEndFacts1 : List SFact := mmpm_node_rpmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmpEndFacts0
theorem mmpm_node_rpmmmmpEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rpmmmmpEndInput mmpm_node_rpmmmmpEndFacts0 mmpm_node_rpmmmmpEndSignData1 = some mmpm_node_rpmmmmpEndFacts1 := by
  decide +kernel

def mmpm_node_rpmmmmpEndSignData2 : List SignStep := (mmpm_node_rpmmmmpEnd.signs.drop 8).take 8
def mmpm_node_rpmmmmpEndFacts2 : List SFact := mmpm_node_rpmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmpEndFacts1
theorem mmpm_node_rpmmmmpEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rpmmmmpEndInput mmpm_node_rpmmmmpEndFacts1 mmpm_node_rpmmmmpEndSignData2 = some mmpm_node_rpmmmmpEndFacts2 := by
  decide +kernel

def mmpm_node_rpmmmmpEndSignData3 : List SignStep := (mmpm_node_rpmmmmpEnd.signs.drop 16).take 8
def mmpm_node_rpmmmmpEndFacts3 : List SFact := mmpm_node_rpmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmpEndFacts2
theorem mmpm_node_rpmmmmpEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rpmmmmpEndInput mmpm_node_rpmmmmpEndFacts2 mmpm_node_rpmmmmpEndSignData3 = some mmpm_node_rpmmmmpEndFacts3 := by
  decide +kernel

def mmpm_node_rpmmmmpEndSignData4 : List SignStep := (mmpm_node_rpmmmmpEnd.signs.drop 24).take 6
def mmpm_node_rpmmmmpEndFacts4 : List SFact := mmpm_node_rpmmmmpEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmpEndFacts3
theorem mmpm_node_rpmmmmpEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rpmmmmpEndInput mmpm_node_rpmmmmpEndFacts3 mmpm_node_rpmmmmpEndSignData4 = some mmpm_node_rpmmmmpEndFacts4 := by
  decide +kernel

theorem mmpm_node_rpmmmmpEndSigns_checked :
    replaySigns .mmpm mmpm_node_rpmmmmpEndInput mmpm_node_rpmmmmpEndFacts0 mmpm_node_rpmmmmpEnd.signs = some mmpm_node_rpmmmmpEndFacts4 := by
  let chunks := mmpm_node_rpmmmmpEndSignData1 ++ (mmpm_node_rpmmmmpEndSignData2 ++ (mmpm_node_rpmmmmpEndSignData3 ++ (mmpm_node_rpmmmmpEndSignData4)))
  have hSteps : chunks = mmpm_node_rpmmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmmmmpEndInput mmpm_node_rpmmmmpEndFacts0 steps = some mmpm_node_rpmmmmpEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rpmmmmpEndSigns1_checked (replaySigns_compose mmpm_node_rpmmmmpEndSigns2_checked (replaySigns_compose mmpm_node_rpmmmmpEndSigns3_checked (mmpm_node_rpmmmmpEndSigns4_checked))))

theorem mmpm_node_rpmmmmpEnd_checked : mmpm_node_rpmmmmpEnd.check .mmpm mmpm_node_rpmmmmpEndInput (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))) = true := by
  apply GeometricLeaf.check_of_parts mmpm_node_rpmmmmpEndSigns_checked
  decide +kernel

def mmpm_node_rpmmmmp : Branch :=
  .geometry mmpm_node_rpmmmmpEnd

theorem mmpm_node_rpmmmmp_checked : mmpm_node_rpmmmmp.check .mmpm [((mkRat (88807) 200000), (mkRat (912637) 1000000)), ((mkRat (102293) 250000), (mkRat (816409) 1000000)), ((mkRat (113913) 1000000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (108391) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (158543) 500000), (mkRat (653041) 1000000)), ((mkRat (243523) 1000000), (mkRat (150589) 250000)), ((mkRat (2766) 3125), 1), ((mkRat (886657) 1000000), 1), ((mkRat (674567) 1000000), (mkRat (179009) 200000)), ((mkRat (19709) 50000), (mkRat (8129) 12500)), ((mkRat (80931) 200000), (mkRat (41273) 62500)), ((mkRat (159699) 250000), (mkRat (877329) 1000000))] (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))) = true := by
  change mmpm_node_rpmmmmpEnd.check .mmpm mmpm_node_rpmmmmpEndInput (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))) = true
  rw [mmpm_node_rpmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
