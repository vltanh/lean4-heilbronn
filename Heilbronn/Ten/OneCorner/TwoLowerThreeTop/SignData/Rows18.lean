module

public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerThreeTop

open Cover SignTrace
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathTTTpmppmmm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false]

def stepsTTTpmppmmm : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,1,2,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,1,2,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false)]

def tableTTTpmppmmm : List SFact := conclusions (initial ++ pathTTTpmppmmm) stepsTTTpmppmmm

theorem traceTTTpmppmmm_checked : replay (initial ++ pathTTTpmppmmm) stepsTTTpmppmmm = some tableTTTpmppmmm := by decide +kernel

def pathTTTpmppmmpmmmmmm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (0,3,5) false]

def stepsTTTpmppmmpmmmmmm : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableTTTpmppmmpmmmmmm : List SFact := conclusions (initial ++ pathTTTpmppmmpmmmmmm) stepsTTTpmppmmpmmmmmm

theorem traceTTTpmppmmpmmmmmm_checked : replay (initial ++ pathTTTpmppmmpmmmmmm) stepsTTTpmppmmpmmmmmm = some tableTTTpmppmmpmmmmmm := by decide +kernel

def pathTTTpmppmmpmmmmmpmm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) false,Bracket.fact (5,8,9) false]

def stepsTTTpmppmmpmmmmmpmm : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableTTTpmppmmpmmmmmpmm : List SFact := conclusions (initial ++ pathTTTpmppmmpmmmmmpmm) stepsTTTpmppmmpmmmmmpmm

theorem traceTTTpmppmmpmmmmmpmm_checked : replay (initial ++ pathTTTpmppmmpmmmmmpmm) stepsTTTpmppmmpmmmmmpmm = some tableTTTpmppmmpmmmmmpmm := by decide +kernel

def pathTTTpmppmmpmmmmmpmpm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) false,Bracket.fact (5,8,9) true,Bracket.fact (6,7,8) false]

def stepsTTTpmppmmpmmmmmpmpm : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableTTTpmppmmpmmmmmpmpm : List SFact := conclusions (initial ++ pathTTTpmppmmpmmmmmpmpm) stepsTTTpmppmmpmmmmmpmpm

theorem traceTTTpmppmmpmmmmmpmpm_checked : replay (initial ++ pathTTTpmppmmpmmmmmpmpm) stepsTTTpmppmmpmmmmmpmpm = some tableTTTpmppmmpmmmmmpmpm := by decide +kernel

def pathTTTpmppmmpmmmmmpmpp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) false,Bracket.fact (5,8,9) true,Bracket.fact (6,7,8) true]

def stepsTTTpmppmmpmmmmmpmpp : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableTTTpmppmmpmmmmmpmpp : List SFact := conclusions (initial ++ pathTTTpmppmmpmmmmmpmpp) stepsTTTpmppmmpmmmmmpmpp

theorem traceTTTpmppmmpmmmmmpmpp_checked : replay (initial ++ pathTTTpmppmmpmmmmmpmpp) stepsTTTpmppmmpmmmmmpmpp = some tableTTTpmppmmpmmmmmpmpp := by decide +kernel

def pathTTTpmppmmpmmmmmpp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) true]

def stepsTTTpmppmmpmmmmmpp : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableTTTpmppmmpmmmmmpp : List SFact := conclusions (initial ++ pathTTTpmppmmpmmmmmpp) stepsTTTpmppmmpmmmmmpp

theorem traceTTTpmppmmpmmmmmpp_checked : replay (initial ++ pathTTTpmppmmpmmmmmpp) stepsTTTpmppmmpmmmmmpp = some tableTTTpmppmmpmmmmmpp := by decide +kernel

def pathTTTpmppmmpmmmmp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) true]

def stepsTTTpmppmmpmmmmp : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false)]

def tableTTTpmppmmpmmmmp : List SFact := conclusions (initial ++ pathTTTpmppmmpmmmmp) stepsTTTpmppmmpmmmmp

theorem traceTTTpmppmmpmmmmp_checked : replay (initial ++ pathTTTpmppmmpmmmmp) stepsTTTpmppmmpmmmmp = some tableTTTpmppmmpmmmmp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerThreeTop
