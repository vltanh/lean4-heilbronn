module

public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerThreeTop

open Cover SignTrace
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathTTTmmppppmmmp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) true]

def stepsTTTmmppppmmmp : List Step :=
  [.capacity ⟨(2,3,8),[7],9,Bracket.fact (8,2,9) false⟩ true (104186960143/205662250000),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,3,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,3,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableTTTmmppppmmmp : List SFact := conclusions (initial ++ pathTTTmmppppmmmp) stepsTTTmmppppmmmp

theorem traceTTTmmppppmmmp_checked : replay (initial ++ pathTTTmmppppmmmp) stepsTTTmmppppmmmp = some tableTTTmmppppmmmp := by decide +kernel

def pathTTTmmppppmmp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true]

def stepsTTTmmppppmmp : List Step :=
  [.plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,3,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,3,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableTTTmmppppmmp : List SFact := conclusions (initial ++ pathTTTmmppppmmp) stepsTTTmmppppmmp

theorem traceTTTmmppppmmp_checked : replay (initial ++ pathTTTmmppppmmp) stepsTTTmmppppmmp = some tableTTTmmppppmmp := by decide +kernel

def pathTTTmmppppmp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) true]

def stepsTTTmmppppmp : List Step :=
  [.plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,6,8,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,3,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,3,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,2,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableTTTmmppppmp : List SFact := conclusions (initial ++ pathTTTmmppppmp) stepsTTTmmppppmp

theorem traceTTTmmppppmp_checked : replay (initial ++ pathTTTmmppppmp) stepsTTTmmppppmp = some tableTTTmmppppmp := by decide +kernel

def pathTTTmmppppp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) true]

def stepsTTTmmppppp : List Step :=
  [.plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,6,8) true),
   .plucker ⟨0,1,6,7,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,3,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,3,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,2,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableTTTmmppppp : List SFact := conclusions (initial ++ pathTTTmmppppp) stepsTTTmmppppp

theorem traceTTTmmppppp_checked : replay (initial ++ pathTTTmmppppp) stepsTTTmmppppp = some tableTTTmmppppp := by decide +kernel

def pathTTTmpmmm : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false]

def stepsTTTmpmmm : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨3,0,7,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,1,2,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,1,2,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,3,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨9,0,4,7,8⟩ (Bracket.fact (9,4,8) false),
   .capacity ⟨(3,5,8),[7],9,Bracket.fact (5,8,9) true⟩ false (559214233393/822649000000),
   .plucker ⟨5,1,7,8,9⟩ (Bracket.fact (5,7,9) true)]

def tableTTTmpmmm : List SFact := conclusions (initial ++ pathTTTmpmmm) stepsTTTmpmmm

theorem traceTTTmpmmm_checked : replay (initial ++ pathTTTmpmmm) stepsTTTmpmmm = some tableTTTmpmmm := by decide +kernel

def pathTTTmpmmpmmmmmm : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (1,7,9) false,Bracket.fact (0,3,5) false]

def stepsTTTmpmmpmmmmmm : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,7,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,0,2,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨9,0,1,7,8⟩ (Bracket.fact (9,1,8) false),
   .plucker ⟨9,0,4,7,8⟩ (Bracket.fact (9,4,8) false)]

def tableTTTmpmmpmmmmmm : List SFact := conclusions (initial ++ pathTTTmpmmpmmmmmm) stepsTTTmpmmpmmmmmm

theorem traceTTTmpmmpmmmmmm_checked : replay (initial ++ pathTTTmpmmpmmmmmm) stepsTTTmpmmpmmmmmm = some tableTTTmpmmpmmmmmm := by decide +kernel

def pathTTTmpmmpmmmmmpmm : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (1,7,9) false,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) false,Bracket.fact (5,7,8) false]

def stepsTTTmpmmpmmmmmpmm : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨3,0,7,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,0,2,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨9,0,1,7,8⟩ (Bracket.fact (9,1,8) false),
   .plucker ⟨9,0,4,7,8⟩ (Bracket.fact (9,4,8) false)]

def tableTTTmpmmpmmmmmpmm : List SFact := conclusions (initial ++ pathTTTmpmmpmmmmmpmm) stepsTTTmpmmpmmmmmpmm

theorem traceTTTmpmmpmmmmmpmm_checked : replay (initial ++ pathTTTmpmmpmmmmmpmm) stepsTTTmpmmpmmmmmpmm = some tableTTTmpmmpmmmmmpmm := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerThreeTop
