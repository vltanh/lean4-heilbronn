module

public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerThreeTop

open Cover SignTrace
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathTTTpmpmmmpp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) true]

def stepsTTTpmpmmmpp : List Step :=
  [.plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,6,8) true),
   .plucker ⟨0,1,6,7,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,2,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,4,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) true)]

def tableTTTpmpmmmpp : List SFact := conclusions (initial ++ pathTTTpmpmmmpp) stepsTTTpmpmmmpp

theorem traceTTTpmpmmmpp_checked : replay (initial ++ pathTTTpmpmmmpp) stepsTTTpmpmmmpp = some tableTTTpmpmmmpp := by decide +kernel

def pathTTTpmpmmpm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false]

def stepsTTTpmpmmpm : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,4,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) true),
   .capacity ⟨(0,4,7),[5,8,9],6,Bracket.fact (0,4,6) true⟩ false (890506357/907000000),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableTTTpmpmmpm : List SFact := conclusions (initial ++ pathTTTpmpmmpm) stepsTTTpmpmmpm

theorem traceTTTpmpmmpm_checked : replay (initial ++ pathTTTpmpmmpm) stepsTTTpmpmmpm = some tableTTTpmpmmpm := by decide +kernel

def pathTTTpmpmmppm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false]

def stepsTTTpmpmmppm : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,4,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) true)]

def tableTTTpmpmmppm : List SFact := conclusions (initial ++ pathTTTpmpmmppm) stepsTTTpmpmmppm

theorem traceTTTpmpmmppm_checked : replay (initial ++ pathTTTpmpmmppm) stepsTTTpmpmmppm = some tableTTTpmpmmppm := by decide +kernel

def pathTTTpmpmmppp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) true]

def stepsTTTpmpmmppp : List Step :=
  [.plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,6,8) true),
   .plucker ⟨0,1,6,7,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,2,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,4,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) true)]

def tableTTTpmpmmppp : List SFact := conclusions (initial ++ pathTTTpmpmmppp) stepsTTTpmpmmppp

theorem traceTTTpmpmmppp_checked : replay (initial ++ pathTTTpmpmmppp) stepsTTTpmpmmppp = some tableTTTpmpmmppp := by decide +kernel

def pathTTTpmpmpmm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (7,8,9) false]

def stepsTTTpmpmpmm : List Step :=
  [.plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false)]

def tableTTTpmpmpmm : List SFact := conclusions (initial ++ pathTTTpmpmpmm) stepsTTTpmpmpmm

theorem traceTTTpmpmpmm_checked : replay (initial ++ pathTTTpmpmpmm) stepsTTTpmpmpmm = some tableTTTpmpmpmm := by decide +kernel

def pathTTTpmpmpmp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (7,8,9) true]

def stepsTTTpmpmpmp : List Step :=
  [.plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false)]

def tableTTTpmpmpmp : List SFact := conclusions (initial ++ pathTTTpmpmpmp) stepsTTTpmpmpmp

theorem traceTTTpmpmpmp_checked : replay (initial ++ pathTTTpmpmpmp) stepsTTTpmpmpmp = some tableTTTpmpmpmp := by decide +kernel

def pathTTTpmpmpp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true]

def stepsTTTpmpmpp : List Step :=
  [.plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,4,7,9⟩ (Bracket.fact (8,7,9) true),
   .plucker ⟨8,1,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,1,2,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableTTTpmpmpp : List SFact := conclusions (initial ++ pathTTTpmpmpp) stepsTTTpmpmpp

theorem traceTTTpmpmpp_checked : replay (initial ++ pathTTTpmpmpp) stepsTTTpmpmpp = some tableTTTpmpmpp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerThreeTop
