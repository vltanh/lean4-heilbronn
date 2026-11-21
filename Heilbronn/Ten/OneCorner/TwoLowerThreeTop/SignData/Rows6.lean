module

public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerThreeTop

open Cover SignTrace
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathTTTmmpppmmpp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) true]

def stepsTTTmmpppmmpp : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,3,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,3,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableTTTmmpppmmpp : List SFact := conclusions (initial ++ pathTTTmmpppmmpp) stepsTTTmmpppmmpp

theorem traceTTTmmpppmmpp_checked : replay (initial ++ pathTTTmmpppmmpp) stepsTTTmmpppmmpp = some tableTTTmmpppmmpp := by decide +kernel

def pathTTTmmpppmp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true]

def stepsTTTmmpppmp : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨7,0,1,3,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,3,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) false),
   .plucker ⟨8,1,2,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableTTTmmpppmp : List SFact := conclusions (initial ++ pathTTTmmpppmp) stepsTTTmmpppmp

theorem traceTTTmmpppmp_checked : replay (initial ++ pathTTTmmpppmp) stepsTTTmmpppmp = some tableTTTmmpppmp := by decide +kernel

def pathTTTmmppppmmmmmm : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (0,3,5) false]

def stepsTTTmmppppmmmmmm : List Step :=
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
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,2,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableTTTmmppppmmmmmm : List SFact := conclusions (initial ++ pathTTTmmppppmmmmmm) stepsTTTmmppppmmmmmm

theorem traceTTTmmppppmmmmmm_checked : replay (initial ++ pathTTTmmppppmmmmmm) stepsTTTmmppppmmmmmm = some tableTTTmmppppmmmmmm := by decide +kernel

def pathTTTmmppppmmmmmpmm : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) false,Bracket.fact (3,5,6) false]

def stepsTTTmmppppmmmmmpmm : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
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
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,2,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableTTTmmppppmmmmmpmm : List SFact := conclusions (initial ++ pathTTTmmppppmmmmmpmm) stepsTTTmmppppmmmmmpmm

theorem traceTTTmmppppmmmmmpmm_checked : replay (initial ++ pathTTTmmppppmmmmmpmm) stepsTTTmmppppmmmmmpmm = some tableTTTmmppppmmmmmpmm := by decide +kernel

def pathTTTmmppppmmmmmpmp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) false,Bracket.fact (3,5,6) true]

def stepsTTTmmppppmmmmmpmp : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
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
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,2,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableTTTmmppppmmmmmpmp : List SFact := conclusions (initial ++ pathTTTmmppppmmmmmpmp) stepsTTTmmppppmmmmmpmp

theorem traceTTTmmppppmmmmmpmp_checked : replay (initial ++ pathTTTmmppppmmmmmpmp) stepsTTTmmppppmmmmmpmp = some tableTTTmmppppmmmmmpmp := by decide +kernel

def pathTTTmmppppmmmmmpp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) true]

def stepsTTTmmppppmmmmmpp : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,2,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,2,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableTTTmmppppmmmmmpp : List SFact := conclusions (initial ++ pathTTTmmppppmmmmmpp) stepsTTTmmppppmmmmmpp

theorem traceTTTmmppppmmmmmpp_checked : replay (initial ++ pathTTTmmppppmmmmmpp) stepsTTTmmppppmmmmmpp = some tableTTTmmppppmmmmmpp := by decide +kernel

def pathTTTmmppppmmmmp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) true]

def stepsTTTmmppppmmmmp : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,3,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,2,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false)]

def tableTTTmmppppmmmmp : List SFact := conclusions (initial ++ pathTTTmmppppmmmmp) stepsTTTmmppppmmmmp

theorem traceTTTmmppppmmmmp_checked : replay (initial ++ pathTTTmmppppmmmmp) stepsTTTmmppppmmmmp = some tableTTTmmppppmmmmp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerThreeTop
