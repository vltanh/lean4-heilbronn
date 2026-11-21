module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathTLU : List SFact := []

def stepsTLU : List Step :=
  [.plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,9) true),
   .plucker ⟨1,0,4,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) false),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨4,0,1,2,9⟩ (Bracket.fact (4,2,9) false),
   .plucker ⟨4,0,1,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,0,1,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,1,4,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨6,1,4,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,3,9) false),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) false),
   .capacity ⟨(0,1,8),[9],5,Bracket.fact (8,0,5) true⟩ false (3239749/6167600),
   .capacity ⟨(0,1,8),[9],6,Bracket.fact (8,0,6) true⟩ false (3239749/6167600),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,6,8,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨9,0,1,4,5⟩ (Bracket.fact (9,4,5) false),
   .plucker ⟨9,0,1,4,6⟩ (Bracket.fact (9,4,6) false),
   .plucker ⟨9,0,2,3,5⟩ (Bracket.fact (9,3,5) false),
   .plucker ⟨9,0,2,3,6⟩ (Bracket.fact (9,3,6) false),
   .plucker ⟨9,0,2,5,7⟩ (Bracket.fact (9,5,7) true),
   .plucker ⟨9,0,2,6,7⟩ (Bracket.fact (9,6,7) true)]

def tableTLU : List SFact := conclusions (initial 5 ++ pathTLU) stepsTLU

theorem traceTLU_checked : replay (boundsList 5) (initial 5 ++ pathTLU) stepsTLU = some tableTLU := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
