module

public import Heilbronn.Ten.SixBoundary.SidePairCases.TopSigns

/-! The signed Plücker deductions printed in the lower/side-pair/top note. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.SidePairCases

open Cover SignTrace
open TwoLowerSide (vertices)

set_option maxRecDepth 8192

def topTrace : List (Plucker × SFact) :=
  [(⟨3,0,2,4,7⟩, Bracket.fact (3,0,7) false),
   (⟨3,0,2,4,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,2,5,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,4,7,9⟩, Bracket.fact (3,7,9) true),
   (⟨3,0,4,8,9⟩, Bracket.fact (3,8,9) true),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨4,0,3,5,7⟩, Bracket.fact (4,0,7) true),
   (⟨4,0,3,5,8⟩, Bracket.fact (4,0,8) true),
   (⟨4,0,3,5,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,2,3,5,7⟩, Bracket.fact (4,2,7) true),
   (⟨4,2,3,5,8⟩, Bracket.fact (4,2,8) true),
   (⟨4,2,3,5,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,3,5,6,7⟩, Bracket.fact (4,6,7) true),
   (⟨4,3,5,6,8⟩, Bracket.fact (4,6,8) true),
   (⟨4,3,5,6,9⟩, Bracket.fact (4,6,9) false),
   (⟨5,0,3,4,7⟩, Bracket.fact (5,0,7) true),
   (⟨5,0,3,4,8⟩, Bracket.fact (5,0,8) true),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) true),
   (⟨5,0,4,7,9⟩, Bracket.fact (5,7,9) true),
   (⟨5,0,4,8,9⟩, Bracket.fact (5,8,9) true),
   (⟨5,2,3,4,7⟩, Bracket.fact (5,2,7) true),
   (⟨5,2,3,4,8⟩, Bracket.fact (5,2,8) true),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) true),
   (⟨5,3,4,6,7⟩, Bracket.fact (5,6,7) true),
   (⟨5,3,4,6,8⟩, Bracket.fact (5,6,8) true),
   (⟨5,3,1,6,9⟩, Bracket.fact (5,6,9) true),
   (⟨1,0,2,3,7⟩, Bracket.fact (1,2,7) true),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,3,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,4,7,9⟩, Bracket.fact (1,7,9) true),
   (⟨1,0,4,8,9⟩, Bracket.fact (1,8,9) true),
   (⟨6,3,4,7,9⟩, Bracket.fact (6,7,9) true),
   (⟨6,3,4,8,9⟩, Bracket.fact (6,8,9) true),
   (⟨7,0,3,5,9⟩, Bracket.fact (7,0,9) false),
   (⟨7,2,3,5,9⟩, Bracket.fact (7,2,9) false),
   (⟨8,0,3,5,9⟩, Bracket.fact (8,0,9) false),
   (⟨8,2,3,5,9⟩, Bracket.fact (8,2,9) false)]

def topProvedSigns : List SFact := (applyTrace topStartingSigns topTrace).getD []

set_option maxHeartbeats 0 in
theorem topTrace_checked : applyTrace topStartingSigns topTrace = some topProvedSigns := by
  decide +kernel

/-- Every sign in the replay is an actual signed determinant. -/
theorem topProvedSigns_hold {a h b c e f : ℝ} {X : Fin 4 → Point} (p : Setting a h b c e f X .top) :
    AllHold (SFact.Holds (vertices a h b c e f X)) topProvedSigns :=
  applyTrace_sound (topStartingSigns_hold p) topTrace_checked

end Heilbronn.Ten.SixBoundary.SidePairCases
