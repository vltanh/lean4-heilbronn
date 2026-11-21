module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathTTUmmmp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true]

def stepsTTUmmmp : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,1,3,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,3,9⟩ (Bracket.fact (5,3,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨7,0,1,3,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false)]

def tableTTUmmmp : List SFact := conclusions (initial 2 ++ pathTTUmmmp) stepsTTUmmmp

theorem traceTTUmmmp_checked : replay (boundsList 2) (initial 2 ++ pathTTUmmmp) stepsTTUmmmp = some tableTTUmmmp := by decide +kernel

def pathTTUmmpmmmmmmmm : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (1,7,9) false,Bracket.fact (1,3,9) false,Bracket.fact (2,4,9) false,Bracket.fact (0,3,5) false]

def stepsTTUmmpmmmmmmmm : List Step :=
  [.capacity ⟨(0,2,3),[5],9,Bracket.fact (3,0,9) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,2,9⟩ (Bracket.fact (4,0,9) true),
   .plucker ⟨4,0,2,5,9⟩ (Bracket.fact (4,5,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨4,1,2,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,0,2,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false)]

def tableTTUmmpmmmmmmmm : List SFact := conclusions (initial 2 ++ pathTTUmmpmmmmmmmm) stepsTTUmmpmmmmmmmm

theorem traceTTUmmpmmmmmmmm_checked : replay (boundsList 2) (initial 2 ++ pathTTUmmpmmmmmmmm) stepsTTUmmpmmmmmmmm = some tableTTUmmpmmmmmmmm := by decide +kernel

def pathTTUmmpmmmmmmmp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (1,7,9) false,Bracket.fact (1,3,9) false,Bracket.fact (2,4,9) false,Bracket.fact (0,3,5) true]

def stepsTTUmmpmmmmmmmp : List Step :=
  [.plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,2,9⟩ (Bracket.fact (4,0,9) true),
   .plucker ⟨4,0,2,5,9⟩ (Bracket.fact (4,5,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨4,1,2,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨5,0,1,3,9⟩ (Bracket.fact (5,3,9) true),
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
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .mesh (0,1,3,9,6,5) true,
   .mesh (0,3,1,9,5,6) false,
   .mesh (1,0,3,5,6,9) false,
   .mesh (1,3,0,5,9,6) true,
   .mesh (3,0,1,6,5,9) true,
   .mesh (3,1,0,6,9,5) false]

def tableTTUmmpmmmmmmmp : List SFact := conclusions (initial 2 ++ pathTTUmmpmmmmmmmp) stepsTTUmmpmmmmmmmp

theorem traceTTUmmpmmmmmmmp_checked : replay (boundsList 2) (initial 2 ++ pathTTUmmpmmmmmmmp) stepsTTUmmpmmmmmmmp = some tableTTUmmpmmmmmmmp := by decide +kernel

def pathTTUmmpmmmmmmpmm : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (1,7,9) false,Bracket.fact (1,3,9) false,Bracket.fact (2,4,9) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false]

def stepsTTUmmpmmmmmmpmm : List Step :=
  [.capacity ⟨(0,2,3),[5],9,Bracket.fact (3,0,9) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,9) false),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) false),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,0,2,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .mesh (0,2,4,9,5,6) false,
   .mesh (0,4,2,9,6,5) true,
   .mesh (2,0,4,6,5,9) true,
   .mesh (2,4,0,6,9,5) false,
   .mesh (4,0,2,5,6,9) false,
   .mesh (4,2,0,5,9,6) true]

def tableTTUmmpmmmmmmpmm : List SFact := conclusions (initial 2 ++ pathTTUmmpmmmmmmpmm) stepsTTUmmpmmmmmmpmm

theorem traceTTUmmpmmmmmmpmm_checked : replay (boundsList 2) (initial 2 ++ pathTTUmmpmmmmmmpmm) stepsTTUmmpmmmmmmpmm = some tableTTUmmpmmmmmmpmm := by decide +kernel

def pathTTUmmpmmmmmmpmpmmm : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (1,7,9) false,Bracket.fact (1,3,9) false,Bracket.fact (2,4,9) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (3,6,9) false,Bracket.fact (4,5,9) false,Bracket.fact (5,7,8) false]

def stepsTTUmmpmmmmmmpmpmmm : List Step :=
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
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,0,2,4,8⟩ (Bracket.fact (7,4,8) false)]

def tableTTUmmpmmmmmmpmpmmm : List SFact := conclusions (initial 2 ++ pathTTUmmpmmmmmmpmpmmm) stepsTTUmmpmmmmmmpmpmmm

theorem traceTTUmmpmmmmmmpmpmmm_checked : replay (boundsList 2) (initial 2 ++ pathTTUmmpmmmmmmpmpmmm) stepsTTUmmpmmmmmmpmpmmm = some tableTTUmmpmmmmmmpmpmmm := by decide +kernel

def pathTTUmmpmmmmmmpmpmmp : List SFact := [Bracket.fact (3,7,8) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (1,7,9) false,Bracket.fact (1,3,9) false,Bracket.fact (2,4,9) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (3,6,9) false,Bracket.fact (4,5,9) false,Bracket.fact (5,7,8) true]

def stepsTTUmmpmmmmmmpmpmmp : List Step :=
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
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,0,2,4,8⟩ (Bracket.fact (7,4,8) false)]

def tableTTUmmpmmmmmmpmpmmp : List SFact := conclusions (initial 2 ++ pathTTUmmpmmmmmmpmpmmp) stepsTTUmmpmmmmmmpmpmmp

theorem traceTTUmmpmmmmmmpmpmmp_checked : replay (boundsList 2) (initial 2 ++ pathTTUmmpmmmmmmpmpmmp) stepsTTUmmpmmmmmmpmpmmp = some tableTTUmmpmmmmmmpmpmmp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop
