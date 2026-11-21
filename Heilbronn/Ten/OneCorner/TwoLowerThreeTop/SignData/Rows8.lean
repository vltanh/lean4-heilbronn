module

public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerThreeTop

open Cover SignTrace
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathTTTmpmmpmmmmmpmp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (1,7,9) false,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) false,Bracket.fact (5,7,8) true]

def stepsTTTmpmmpmmmmmpmp : List Step :=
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

def tableTTTmpmmpmmmmmpmp : List SFact := conclusions (initial ++ pathTTTmpmmpmmmmmpmp) stepsTTTmpmmpmmmmmpmp

theorem traceTTTmpmmpmmmmmpmp_checked : replay (initial ++ pathTTTmpmmpmmmmmpmp) stepsTTTmpmmpmmmmmpmp = some tableTTTmpmmpmmmmmpmp := by decide +kernel

def pathTTTmpmmpmmmmmpp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (1,7,9) false,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) true]

def stepsTTTmpmmpmmmmmpp : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨3,0,7,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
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

def tableTTTmpmmpmmmmmpp : List SFact := conclusions (initial ++ pathTTTmpmmpmmmmmpp) stepsTTTmpmmpmmmmmpp

theorem traceTTTmpmmpmmmmmpp_checked : replay (initial ++ pathTTTmpmmpmmmmmpp) stepsTTTmpmmpmmmmmpp = some tableTTTmpmmpmmmmmpp := by decide +kernel

def pathTTTmpmmpmmmmp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (1,7,9) true]

def stepsTTTmpmmpmmmmp : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨3,0,7,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,2,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨9,0,4,7,8⟩ (Bracket.fact (9,4,8) false)]

def tableTTTmpmmpmmmmp : List SFact := conclusions (initial ++ pathTTTmpmmpmmmmp) stepsTTTmpmmpmmmmp

theorem traceTTTmpmmpmmmmp_checked : replay (initial ++ pathTTTmpmmpmmmmp) stepsTTTmpmmpmmmmp = some tableTTTmpmmpmmmmp := by decide +kernel

def pathTTTmpmmpmmmp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) true]

def stepsTTTmpmmpmmmp : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨3,0,7,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,3,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨9,0,4,7,8⟩ (Bracket.fact (9,4,8) false)]

def tableTTTmpmmpmmmp : List SFact := conclusions (initial ++ pathTTTmpmmpmmmp) stepsTTTmpmmpmmmp

theorem traceTTTmpmmpmmmp_checked : replay (initial ++ pathTTTmpmmpmmmp) stepsTTTmpmmpmmmp = some tableTTTmpmmpmmmp := by decide +kernel

def pathTTTmpmmpmmp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true]

def stepsTTTmpmmpmmp : List Step :=
  [.plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨3,0,7,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,3,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨9,0,4,7,8⟩ (Bracket.fact (9,4,8) false)]

def tableTTTmpmmpmmp : List SFact := conclusions (initial ++ pathTTTmpmmpmmp) stepsTTTmpmmpmmp

theorem traceTTTmpmmpmmp_checked : replay (initial ++ pathTTTmpmmpmmp) stepsTTTmpmmpmmp = some tableTTTmpmmpmmp := by decide +kernel

def pathTTTmpmmpmp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) true]

def stepsTTTmpmmpmp : List Step :=
  [.plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,6,8,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨3,0,7,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,3,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,2,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨9,0,4,7,8⟩ (Bracket.fact (9,4,8) false)]

def tableTTTmpmmpmp : List SFact := conclusions (initial ++ pathTTTmpmmpmp) stepsTTTmpmmpmp

theorem traceTTTmpmmpmp_checked : replay (initial ++ pathTTTmpmmpmp) stepsTTTmpmmpmp = some tableTTTmpmmpmp := by decide +kernel

def pathTTTmpmmpp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) true]

def stepsTTTmpmmpp : List Step :=
  [.plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,6,8) true),
   .plucker ⟨0,1,6,7,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨3,0,7,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,3,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,2,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨9,0,4,7,8⟩ (Bracket.fact (9,4,8) false)]

def tableTTTmpmmpp : List SFact := conclusions (initial ++ pathTTTmpmmpp) stepsTTTmpmmpp

theorem traceTTTmpmmpp_checked : replay (initial ++ pathTTTmpmmpp) stepsTTTmpmmpp = some tableTTTmpmmpp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerThreeTop
