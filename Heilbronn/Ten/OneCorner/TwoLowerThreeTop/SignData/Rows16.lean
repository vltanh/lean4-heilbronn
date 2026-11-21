module

public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerThreeTop

open Cover SignTrace
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathTTTmpppppp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) true]

def stepsTTTmpppppp : List Step :=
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
   .plucker ⟨7,0,1,3,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,2,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableTTTmpppppp : List SFact := conclusions (initial ++ pathTTTmpppppp) stepsTTTmpppppp

theorem traceTTTmpppppp_checked : replay (initial ++ pathTTTmpppppp) stepsTTTmpppppp = some tableTTTmpppppp := by decide +kernel

def pathTTTpmmmm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false]

def stepsTTTpmmmm : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨3,0,7,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,1,2,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,1,2,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,3,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,4,9) false),
   .capacity ⟨(3,5,9),[7],8,Bracket.fact (5,9,8) true⟩ false (559214233393/822649000000),
   .plucker ⟨5,1,7,8,9⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,0,5) true),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,2,9) true),
   .plucker ⟨9,0,1,5,8⟩ (Bracket.fact (9,0,5) true)]

def tableTTTpmmmm : List SFact := conclusions (initial ++ pathTTTpmmmm) stepsTTTpmmmm

theorem traceTTTpmmmm_checked : replay (initial ++ pathTTTpmmmm) stepsTTTpmmmm = some tableTTTpmmmm := by decide +kernel

def pathTTTpmmmp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true]

def stepsTTTpmmmp : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨3,0,7,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,3,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,4,9) false)]

def tableTTTpmmmp : List SFact := conclusions (initial ++ pathTTTpmmmp) stepsTTTpmmmp

theorem traceTTTpmmmp_checked : replay (initial ++ pathTTTpmmmp) stepsTTTpmmmp = some tableTTTpmmmp := by decide +kernel

def pathTTTpmmpm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false]

def stepsTTTpmmpm : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨3,0,7,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨7,0,1,3,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,4,9) false),
   .capacity ⟨(3,5,9),[7],8,Bracket.fact (5,9,8) true⟩ false (559214233393/822649000000),
   .plucker ⟨5,1,7,8,9⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,0,5) true),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,2,9) true),
   .plucker ⟨9,0,1,5,8⟩ (Bracket.fact (9,0,5) true),
   .interpolate ⟨6,(0,1,5),5,8,true⟩,
   .interpolate ⟨6,(0,1,5),5,9,true⟩]

def tableTTTpmmpm : List SFact := conclusions (initial ++ pathTTTpmmpm) stepsTTTpmmpm

theorem traceTTTpmmpm_checked : replay (initial ++ pathTTTpmmpm) stepsTTTpmmpm = some tableTTTpmmpm := by decide +kernel

def pathTTTpmmpp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true]

def stepsTTTpmmpp : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨3,0,7,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,3,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,4,9) false)]

def tableTTTpmmpp : List SFact := conclusions (initial ++ pathTTTpmmpp) stepsTTTpmmpp

theorem traceTTTpmmpp_checked : replay (initial ++ pathTTTpmmpp) stepsTTTpmmpp = some tableTTTpmmpp := by decide +kernel

def pathTTTpmpmmmm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false]

def stepsTTTpmpmmmm : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,1,2,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,1,2,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,4,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) true),
   .capacity ⟨(0,4,7),[5,8,9],6,Bracket.fact (0,4,6) true⟩ false (890506357/907000000),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableTTTpmpmmmm : List SFact := conclusions (initial ++ pathTTTpmpmmmm) stepsTTTpmpmmmm

theorem traceTTTpmpmmmm_checked : replay (initial ++ pathTTTpmpmmmm) stepsTTTpmpmmmm = some tableTTTpmpmmmm := by decide +kernel

def pathTTTpmpmmmpm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (3,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false]

def stepsTTTpmpmmmpm : List Step :=
  [.plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,4,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) true)]

def tableTTTpmpmmmpm : List SFact := conclusions (initial ++ pathTTTpmpmmmpm) stepsTTTpmpmmmpm

theorem traceTTTpmpmmmpm_checked : replay (initial ++ pathTTTpmpmmmpm) stepsTTTpmpmmmpm = some tableTTTpmpmmmpm := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerThreeTop
