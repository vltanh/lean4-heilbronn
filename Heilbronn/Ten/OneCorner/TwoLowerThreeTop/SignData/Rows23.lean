module

public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerThreeTop

open Cover SignTrace
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathTTTppm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) true,Bracket.fact (3,7,9) false]

def stepsTTTppm : List Step :=
  [.plucker ⟨3,0,7,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨7,0,1,3,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,1,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,1,2,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,4,9) false)]

def tableTTTppm : List SFact := conclusions (initial ++ pathTTTppm) stepsTTTppm

theorem traceTTTppm_checked : replay (initial ++ pathTTTppm) stepsTTTppm = some tableTTTppm := by decide +kernel

def pathTTTpppmmm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) true,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false]

def stepsTTTpppmmm : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,1,2,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,1,2,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,2,4,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,3,9) false)]

def tableTTTpppmmm : List SFact := conclusions (initial ++ pathTTTpppmmm) stepsTTTpppmmm

theorem traceTTTpppmmm_checked : replay (initial ++ pathTTTpppmmm) stepsTTTpppmmm = some tableTTTpppmmm := by decide +kernel

def pathTTTpppmmpmmmmm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) true,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) false,Bracket.fact (0,3,5) false]

def stepsTTTpppmmpmmmmm : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨8,0,2,4,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,3,9) false),
   .plucker ⟨9,0,1,7,8⟩ (Bracket.fact (9,1,8) false)]

def tableTTTpppmmpmmmmm : List SFact := conclusions (initial ++ pathTTTpppmmpmmmmm) stepsTTTpppmmpmmmmm

theorem traceTTTpppmmpmmmmm_checked : replay (initial ++ pathTTTpppmmpmmmmm) stepsTTTpppmmpmmmmm = some tableTTTpppmmpmmmmm := by decide +kernel

def pathTTTpppmmpmmmmpmm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) true,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) false,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) false,Bracket.fact (6,7,9) false]

def stepsTTTpppmmpmmmmpmm : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨8,0,2,4,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,3,9) false),
   .plucker ⟨9,0,1,7,8⟩ (Bracket.fact (9,1,8) false),
   .plucker ⟨9,0,6,7,8⟩ (Bracket.fact (9,6,8) false)]

def tableTTTpppmmpmmmmpmm : List SFact := conclusions (initial ++ pathTTTpppmmpmmmmpmm) stepsTTTpppmmpmmmmpmm

theorem traceTTTpppmmpmmmmpmm_checked : replay (initial ++ pathTTTpppmmpmmmmpmm) stepsTTTpppmmpmmmmpmm = some tableTTTpppmmpmmmmpmm := by decide +kernel

def pathTTTpppmmpmmmmpmpm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) true,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) false,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) false,Bracket.fact (6,7,9) true,Bracket.fact (6,8,9) false]

def stepsTTTpppmmpmmmmpmpm : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,7,8,9⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,1,9) true),
   .plucker ⟨8,0,2,4,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,3,9) false)]

def tableTTTpppmmpmmmmpmpm : List SFact := conclusions (initial ++ pathTTTpppmmpmmmmpmpm) stepsTTTpppmmpmmmmpmpm

theorem traceTTTpppmmpmmmmpmpm_checked : replay (initial ++ pathTTTpppmmpmmmmpmpm) stepsTTTpppmmpmmmmpmpm = some tableTTTpppmmpmmmmpmpm := by decide +kernel

def pathTTTpppmmpmmmmpmpp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) true,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) false,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) false,Bracket.fact (6,7,9) true,Bracket.fact (6,8,9) true]

def stepsTTTpppmmpmmmmpmpp : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨8,0,2,4,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,3,9) false),
   .plucker ⟨9,0,1,7,8⟩ (Bracket.fact (9,1,8) false)]

def tableTTTpppmmpmmmmpmpp : List SFact := conclusions (initial ++ pathTTTpppmmpmmmmpmpp) stepsTTTpppmmpmmmmpmpp

theorem traceTTTpppmmpmmmmpmpp_checked : replay (initial ++ pathTTTpppmmpmmmmpmpp) stepsTTTpppmmpmmmmpmpp = some tableTTTpppmmpmmmmpmpp := by decide +kernel

def pathTTTpppmmpmmmmpp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) true,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) false,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) true]

def stepsTTTpppmmpmmmmpp : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,7,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨8,0,2,4,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,3,9) false),
   .plucker ⟨9,0,1,7,8⟩ (Bracket.fact (9,1,8) false)]

def tableTTTpppmmpmmmmpp : List SFact := conclusions (initial ++ pathTTTpppmmpmmmmpp) stepsTTTpppmmpmmmmpp

theorem traceTTTpppmmpmmmmpp_checked : replay (initial ++ pathTTTpppmmpmmmmpp) stepsTTTpppmmpmmmmpp = some tableTTTpppmmpmmmmpp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerThreeTop
