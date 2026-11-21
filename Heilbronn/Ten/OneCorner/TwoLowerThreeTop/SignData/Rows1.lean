module

public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerThreeTop

open Cover SignTrace
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathTTTmmmm : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (3,8,9) false,Bracket.fact (7,8,9) false]

def stepsTTTmmmm : List Step :=
  [.plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨7,0,1,3,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,3,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,4,9) false)]

def tableTTTmmmm : List SFact := conclusions (initial ++ pathTTTmmmm) stepsTTTmmmm

theorem traceTTTmmmm_checked : replay (initial ++ pathTTTmmmm) stepsTTTmmmm = some tableTTTmmmm := by decide +kernel

def pathTTTmmmp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (3,8,9) false,Bracket.fact (7,8,9) true]

def stepsTTTmmmp : List Step :=
  [.plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨7,0,1,3,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,3,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,4,9) false)]

def tableTTTmmmp : List SFact := conclusions (initial ++ pathTTTmmmp) stepsTTTmmmp

theorem traceTTTmmmp_checked : replay (initial ++ pathTTTmmmp) stepsTTTmmmp = some tableTTTmmmp := by decide +kernel

def pathTTTmmpmmm : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false]

def stepsTTTmmpmmm : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,1,2,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,1,2,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,3,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,3,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) false),
   .capacity ⟨(3,5,8),[7],9,Bracket.fact (5,8,9) true⟩ false (559214233393/822649000000)]

def tableTTTmmpmmm : List SFact := conclusions (initial ++ pathTTTmmpmmm) stepsTTTmmpmmm

theorem traceTTTmmpmmm_checked : replay (initial ++ pathTTTmmpmmm) stepsTTTmmpmmm = some tableTTTmmpmmm := by decide +kernel

def pathTTTmmpmmpmmmmmmm : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,3,5) false]

def stepsTTTmmpmmpmmmmmmm : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,2,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableTTTmmpmmpmmmmmmm : List SFact := conclusions (initial ++ pathTTTmmpmmpmmmmmmm) stepsTTTmmpmmpmmmmmmm

theorem traceTTTmmpmmpmmmmmmm_checked : replay (initial ++ pathTTTmmpmmpmmmmmmm) stepsTTTmmpmmpmmmmmmm = some tableTTTmmpmmpmmmmmmm := by decide +kernel

def pathTTTmmpmmpmmmmmmpmm : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) false,Bracket.fact (5,7,8) false]

def stepsTTTmmpmmpmmmmmmpmm : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,2,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableTTTmmpmmpmmmmmmpmm : List SFact := conclusions (initial ++ pathTTTmmpmmpmmmmmmpmm) stepsTTTmmpmmpmmmmmmpmm

theorem traceTTTmmpmmpmmmmmmpmm_checked : replay (initial ++ pathTTTmmpmmpmmmmmmpmm) stepsTTTmmpmmpmmmmmmpmm = some tableTTTmmpmmpmmmmmmpmm := by decide +kernel

def pathTTTmmpmmpmmmmmmpmp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) false,Bracket.fact (5,7,8) true]

def stepsTTTmmpmmpmmmmmmpmp : List Step :=
  [.capacity ⟨(3,5,8),[7],9,Bracket.fact (5,8,9) true⟩ false (559214233393/822649000000),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,7,8,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,2,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableTTTmmpmmpmmmmmmpmp : List SFact := conclusions (initial ++ pathTTTmmpmmpmmmmmmpmp) stepsTTTmmpmmpmmmmmmpmp

theorem traceTTTmmpmmpmmmmmmpmp_checked : replay (initial ++ pathTTTmmpmmpmmmmmmpmp) stepsTTTmmpmmpmmmmmmpmp = some tableTTTmmpmmpmmmmmmpmp := by decide +kernel

def pathTTTmmpmmpmmmmmmpp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) true]

def stepsTTTmmpmmpmmmmmmpp : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,2,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableTTTmmpmmpmmmmmmpp : List SFact := conclusions (initial ++ pathTTTmmpmmpmmmmmmpp) stepsTTTmmpmmpmmmmmmpp

theorem traceTTTmmpmmpmmmmmmpp_checked : replay (initial ++ pathTTTmmpmmpmmmmmmpp) stepsTTTmmpmmpmmmmmmpp = some tableTTTmmpmmpmmmmmmpp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerThreeTop
