module

public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerThreeTop

open Cover SignTrace
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathTTTpmppmmpmmmp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) true]

def stepsTTTpmppmmpmmmp : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableTTTpmppmmpmmmp : List SFact := conclusions (initial ++ pathTTTpmppmmpmmmp) stepsTTTpmppmmpmmmp

theorem traceTTTpmppmmpmmmp_checked : replay (initial ++ pathTTTpmppmmpmmmp) stepsTTTpmppmmpmmmp = some tableTTTpmppmmpmmmp := by decide +kernel

def pathTTTpmppmmpmmp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true]

def stepsTTTpmppmmpmmp : List Step :=
  [.plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false)]

def tableTTTpmppmmpmmp : List SFact := conclusions (initial ++ pathTTTpmppmmpmmp) stepsTTTpmppmmpmmp

theorem traceTTTpmppmmpmmp_checked : replay (initial ++ pathTTTpmppmmpmmp) stepsTTTpmppmmpmmp = some tableTTTpmppmmpmmp := by decide +kernel

def pathTTTpmppmmpmp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) true]

def stepsTTTpmppmmpmp : List Step :=
  [.plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,6,8,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false)]

def tableTTTpmppmmpmp : List SFact := conclusions (initial ++ pathTTTpmppmmpmp) stepsTTTpmppmmpmp

theorem traceTTTpmppmmpmp_checked : replay (initial ++ pathTTTpmppmmpmp) stepsTTTpmppmmpmp = some tableTTTpmppmmpmp := by decide +kernel

def pathTTTpmppmmpp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) true]

def stepsTTTpmppmmpp : List Step :=
  [.plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,6,8) true),
   .plucker ⟨0,1,6,7,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,2,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false)]

def tableTTTpmppmmpp : List SFact := conclusions (initial ++ pathTTTpmppmmpp) stepsTTTpmppmmpp

theorem traceTTTpmppmmpp_checked : replay (initial ++ pathTTTpmppmmpp) stepsTTTpmppmmpp = some tableTTTpmppmmpp := by decide +kernel

def pathTTTpmppmpmmmm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) false,Bracket.fact (1,7,8) false]

def stepsTTTpmppmpmmmm : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,6,9) false),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableTTTpmppmpmmmm : List SFact := conclusions (initial ++ pathTTTpmppmpmmmm) stepsTTTpmppmpmmmm

theorem traceTTTpmppmpmmmm_checked : replay (initial ++ pathTTTpmppmpmmmm) stepsTTTpmppmpmmmm = some tableTTTpmppmpmmmm := by decide +kernel

def pathTTTpmppmpmmmp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) false,Bracket.fact (1,7,8) true]

def stepsTTTpmppmpmmmp : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,6,9) false),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableTTTpmppmpmmmp : List SFact := conclusions (initial ++ pathTTTpmppmpmmmp) stepsTTTpmppmpmmmp

theorem traceTTTpmppmpmmmp_checked : replay (initial ++ pathTTTpmppmpmmmp) stepsTTTpmppmpmmmp = some tableTTTpmppmpmmmp := by decide +kernel

def pathTTTpmppmpmmp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) true]

def stepsTTTpmppmpmmp : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableTTTpmppmpmmp : List SFact := conclusions (initial ++ pathTTTpmppmpmmp) stepsTTTpmppmpmmp

theorem traceTTTpmppmpmmp_checked : replay (initial ++ pathTTTpmppmpmmp) stepsTTTpmppmpmmp = some tableTTTpmppmpmmp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerThreeTop
