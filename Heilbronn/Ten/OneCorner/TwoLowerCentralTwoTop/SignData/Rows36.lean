module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathTUTpppmmp : List SFact := [Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) true]

def stepsTUTpppmmp : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,4,8⟩ (Bracket.fact (5,4,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,4,6⟩ (Bracket.fact (8,4,6) true),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableTUTpppmmp : List SFact := conclusions (initial 1 ++ pathTUTpppmmp) stepsTUTpppmmp

theorem traceTUTpppmmp_checked : replay (boundsList 1) (initial 1 ++ pathTUTpppmmp) stepsTUTpppmmp = some tableTUTpppmmp := by decide +kernel

def pathTUTpppmp : List SFact := [Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true]

def stepsTUTpppmp : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,3,8⟩ (Bracket.fact (5,3,8) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false)]

def tableTUTpppmp : List SFact := conclusions (initial 1 ++ pathTUTpppmp) stepsTUTpppmp

theorem traceTUTpppmp_checked : replay (boundsList 1) (initial 1 ++ pathTUTpppmp) stepsTUTpppmp = some tableTUTpppmp := by decide +kernel

def pathTUTppppmmmmmmmm : List SFact := [Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) false,Bracket.fact (0,3,5) false]

def stepsTUTppppmmmmmmmm : List Step :=
  [.capacity ⟨(0,2,3),[5],8,Bracket.fact (3,0,8) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,2,5,8⟩ (Bracket.fact (4,5,8) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,1,2,6,8⟩ (Bracket.fact (4,6,8) true),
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
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .capacity ⟨(2,3,6),[5],8,Bracket.fact (3,6,8) false⟩ true (150836797/226750000)]

def tableTUTppppmmmmmmmm : List SFact := conclusions (initial 1 ++ pathTUTppppmmmmmmmm) stepsTUTppppmmmmmmmm

theorem traceTUTppppmmmmmmmm_checked : replay (boundsList 1) (initial 1 ++ pathTUTppppmmmmmmmm) stepsTUTppppmmmmmmmm = some tableTUTppppmmmmmmmm := by decide +kernel

def pathTUTppppmmmmmmmp : List SFact := [Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) false,Bracket.fact (0,3,5) true]

def stepsTUTppppmmmmmmmp : List Step :=
  [.plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,2,5,8⟩ (Bracket.fact (4,5,8) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,1,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨5,0,1,3,8⟩ (Bracket.fact (5,3,8) true),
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
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .mesh (0,1,3,8,6,5) true,
   .mesh (0,3,1,8,5,6) false,
   .mesh (1,0,3,5,6,8) false,
   .mesh (1,3,0,5,8,6) true,
   .mesh (3,0,1,6,5,8) true,
   .mesh (3,1,0,6,8,5) false]

def tableTUTppppmmmmmmmp : List SFact := conclusions (initial 1 ++ pathTUTppppmmmmmmmp) stepsTUTppppmmmmmmmp

theorem traceTUTppppmmmmmmmp_checked : replay (boundsList 1) (initial 1 ++ pathTUTppppmmmmmmmp) stepsTUTppppmmmmmmmp = some tableTUTppppmmmmmmmp := by decide +kernel

def pathTUTppppmmmmmmpm : List SFact := [Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) false]

def stepsTUTppppmmmmmmpm : List Step :=
  [.capacity ⟨(0,2,3),[5],8,Bracket.fact (3,0,8) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨8,0,1,4,6⟩ (Bracket.fact (8,4,6) true),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .capacity ⟨(2,3,6),[5],8,Bracket.fact (3,6,8) false⟩ true (150836797/226750000)]

def tableTUTppppmmmmmmpm : List SFact := conclusions (initial 1 ++ pathTUTppppmmmmmmpm) stepsTUTppppmmmmmmpm

theorem traceTUTppppmmmmmmpm_checked : replay (boundsList 1) (initial 1 ++ pathTUTppppmmmmmmpm) stepsTUTppppmmmmmmpm = some tableTUTppppmmmmmmpm := by decide +kernel

def pathTUTppppmmmmmmpp : List SFact := [Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) true]

def stepsTUTppppmmmmmmpp : List Step :=
  [.plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,3,8⟩ (Bracket.fact (5,3,8) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨8,0,1,4,6⟩ (Bracket.fact (8,4,6) true),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .mesh (0,1,3,8,6,5) true,
   .mesh (0,3,1,8,5,6) false,
   .mesh (1,0,3,5,6,8) false,
   .mesh (1,3,0,5,8,6) true,
   .mesh (3,0,1,6,5,8) true,
   .mesh (3,1,0,6,8,5) false]

def tableTUTppppmmmmmmpp : List SFact := conclusions (initial 1 ++ pathTUTppppmmmmmmpp) stepsTUTppppmmmmmmpp

theorem traceTUTppppmmmmmmpp_checked : replay (boundsList 1) (initial 1 ++ pathTUTppppmmmmmmpp) stepsTUTppppmmmmmmpp = some tableTUTppppmmmmmmpp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop
