module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignReplay

/-! Reuse a sign table after its derivations have been checked. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open Cover SignTrace
open Pentagon (meshFacts)

/-- The proposed conclusions are kept in the same order as the checked sign replay. -/
def SignStep.proposed : SignStep → List SFact
  | .box t sg _ => [t.fact sg]
  | .outside _ v => [v.target]
  | .line l => [l.fact]
  | .plucker _ f => [f]
  | .mesh l sg => meshFacts l sg

def signConclusions (tb : List SFact) (steps : List SignStep) : List SFact :=
  steps.foldl (fun tb step => step.proposed ++ tb) tb

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
