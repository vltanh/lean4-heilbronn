module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathTTUppmpmmmmmpmp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) false,Bracket.fact (1,3,9) false,Bracket.fact (2,4,9) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true]

def stepsTTUppmpmmmmmpmp : List Step :=
  [.capacity ⟨(0,1,4),[6],9,Bracket.fact (4,0,9) true⟩ false (628/907),
   .capacity ⟨(0,2,3),[5],9,Bracket.fact (3,0,9) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) false),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false)]

def tableTTUppmpmmmmmpmp : List SFact := conclusions (initial 2 ++ pathTTUppmpmmmmmpmp) stepsTTUppmpmmmmmpmp

theorem traceTTUppmpmmmmmpmp_checked : replay (boundsList 2) (initial 2 ++ pathTTUppmpmmmmmpmp) stepsTTUppmpmmmmmpmp = some tableTTUppmpmmmmmpmp := by decide +kernel

def pathTTUppmpmmmmmppm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) false,Bracket.fact (1,3,9) false,Bracket.fact (2,4,9) true,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) false]

def stepsTTUppmpmmmmmppm : List Step :=
  [.plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,9) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) false),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,3,9⟩ (Bracket.fact (5,3,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .mesh (0,1,3,9,6,5) true,
   .mesh (0,3,1,9,5,6) false,
   .mesh (1,0,3,5,6,9) false,
   .mesh (1,3,0,5,9,6) true,
   .mesh (3,0,1,6,5,9) true,
   .mesh (3,1,0,6,9,5) false,
   .mesh (0,2,4,9,5,6) false,
   .mesh (0,4,2,9,6,5) true,
   .mesh (2,0,4,6,5,9) true,
   .mesh (2,4,0,6,9,5) false,
   .mesh (4,0,2,5,6,9) false,
   .mesh (4,2,0,5,9,6) true,
   .mesh (0,3,4,9,5,6) false,
   .mesh (0,4,3,9,6,5) true,
   .mesh (3,0,4,6,5,9) true,
   .mesh (3,4,0,6,9,5) false,
   .mesh (4,0,3,5,6,9) false,
   .mesh (4,3,0,5,9,6) true]

def tableTTUppmpmmmmmppm : List SFact := conclusions (initial 2 ++ pathTTUppmpmmmmmppm) stepsTTUppmpmmmmmppm

theorem traceTTUppmpmmmmmppm_checked : replay (boundsList 2) (initial 2 ++ pathTTUppmpmmmmmppm) stepsTTUppmpmmmmmppm = some tableTTUppmpmmmmmppm := by decide +kernel

def pathTTUppmpmmmmmpppm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) false,Bracket.fact (1,3,9) false,Bracket.fact (2,4,9) true,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) true,Bracket.fact (4,5,9) false]

def stepsTTUppmpmmmmmpppm : List Step :=
  [.capacity ⟨(0,1,4),[6],9,Bracket.fact (4,0,9) true⟩ false (628/907),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) false),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,3,9⟩ (Bracket.fact (5,3,9) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .mesh (0,1,3,9,6,5) true,
   .mesh (0,3,1,9,5,6) false,
   .mesh (1,0,3,5,6,9) false,
   .mesh (1,3,0,5,9,6) true,
   .mesh (3,0,1,6,5,9) true,
   .mesh (3,1,0,6,9,5) false]

def tableTTUppmpmmmmmpppm : List SFact := conclusions (initial 2 ++ pathTTUppmpmmmmmpppm) stepsTTUppmpmmmmmpppm

theorem traceTTUppmpmmmmmpppm_checked : replay (boundsList 2) (initial 2 ++ pathTTUppmpmmmmmpppm) stepsTTUppmpmmmmmpppm = some tableTTUppmpmmmmmpppm := by decide +kernel

def pathTTUppmpmmmmmpppp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) false,Bracket.fact (1,3,9) false,Bracket.fact (2,4,9) true,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) true,Bracket.fact (4,5,9) true]

def stepsTTUppmpmmmmmpppp : List Step :=
  [.capacity ⟨(0,1,4),[6],9,Bracket.fact (4,0,9) true⟩ false (628/907),
   .capacity ⟨(2,4,5),[9],6,Bracket.fact (4,5,6) false⟩ true (628/907),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) false),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,3,9⟩ (Bracket.fact (5,3,9) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .mesh (0,1,3,9,6,5) true,
   .mesh (0,3,1,9,5,6) false,
   .mesh (1,0,3,5,6,9) false,
   .mesh (1,3,0,5,9,6) true,
   .mesh (3,0,1,6,5,9) true,
   .mesh (3,1,0,6,9,5) false]

def tableTTUppmpmmmmmpppp : List SFact := conclusions (initial 2 ++ pathTTUppmpmmmmmpppp) stepsTTUppmpmmmmmpppp

theorem traceTTUppmpmmmmmpppp_checked : replay (boundsList 2) (initial 2 ++ pathTTUppmpmmmmmpppp) stepsTTUppmpmmmmmpppp = some tableTTUppmpmmmmmpppp := by decide +kernel

def pathTTUppmpmmmmpmm : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) false,Bracket.fact (1,3,9) true,Bracket.fact (2,4,9) false,Bracket.fact (0,3,5) false]

def stepsTTUppmpmmmmpmm : List Step :=
  [.capacity ⟨(0,2,3),[5],9,Bracket.fact (3,0,9) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,2,9⟩ (Bracket.fact (4,0,9) true),
   .plucker ⟨4,0,2,5,9⟩ (Bracket.fact (4,5,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨4,1,2,6,9⟩ (Bracket.fact (4,6,9) true),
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
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨9,0,1,7,8⟩ (Bracket.fact (9,1,8) false)]

def tableTTUppmpmmmmpmm : List SFact := conclusions (initial 2 ++ pathTTUppmpmmmmpmm) stepsTTUppmpmmmmpmm

theorem traceTTUppmpmmmmpmm_checked : replay (boundsList 2) (initial 2 ++ pathTTUppmpmmmmpmm) stepsTTUppmpmmmmpmm = some tableTTUppmpmmmmpmm := by decide +kernel

def pathTTUppmpmmmmpmp : List SFact := [Bracket.fact (3,7,8) true,Bracket.fact (4,7,8) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) false,Bracket.fact (1,3,9) true,Bracket.fact (2,4,9) false,Bracket.fact (0,3,5) true]

def stepsTTUppmpmmmmpmp : List Step :=
  [.plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨3,0,1,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,2,9⟩ (Bracket.fact (4,0,9) true),
   .plucker ⟨4,0,2,5,9⟩ (Bracket.fact (4,5,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨4,1,2,6,9⟩ (Bracket.fact (4,6,9) true),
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
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨9,0,1,7,8⟩ (Bracket.fact (9,1,8) false)]

def tableTTUppmpmmmmpmp : List SFact := conclusions (initial 2 ++ pathTTUppmpmmmmpmp) stepsTTUppmpmmmmpmp

theorem traceTTUppmpmmmmpmp_checked : replay (boundsList 2) (initial 2 ++ pathTTUppmpmmmmpmp) stepsTTUppmpmmmmpmp = some tableTTUppmpmmmmpmp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop
