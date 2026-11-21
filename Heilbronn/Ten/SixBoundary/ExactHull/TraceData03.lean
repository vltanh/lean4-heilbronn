module

public import Heilbronn.Ten.SixBoundary.ExactHull.Signs
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.LineCut

/-! The printed orientation tree for one lower-line root. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cover SignTrace
open TwoLowerCaps (TopDeduction topReplay)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def assumptionsN0374 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) false]

def initialN0374 : List SFact := assumptionsN0374 ++ startingSigns false

def deductionsN0374 : List TopDeduction :=
  [.basic (.plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false)),
   .basic (.plucker ⟨3,0,2,1,9⟩ (Bracket.fact (3,0,9) false)),
   .basic (.plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true)),
   .basic (.plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true)),
   .basic (.plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true)),
   .basic (.plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true)),
   .basic (.plucker ⟨1,0,3,4,6⟩ (Bracket.fact (1,4,6) false)),
   .basic (.plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false)),
   .basic (.plucker ⟨6,0,3,4,7⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,2,3,4,7⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨7,0,3,4,6⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,6⟩ (Bracket.fact (7,2,4) true))]

def signsN0374 : List SFact := (deductionsN0374.reverse.map TopDeduction.fact) ++ initialN0374

theorem traceN0374_checked : topReplay initialN0374 deductionsN0374 = some signsN0374 := by
  decide +kernel

end Heilbronn.Ten.SixBoundary.ExactHull
