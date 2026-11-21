module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathTUTppmpmmmmmmmmmp : List SFact := [Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false,Bracket.fact (3,6,8) true]

def stepsTUTppmpmmmmmmmmmp : List Step :=
  [.capacity ⟨(0,2,3),[5],8,Bracket.fact (3,0,8) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,2,5,8⟩ (Bracket.fact (4,5,8) true),
   .plucker ⟨4,0,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false)]

def tableTUTppmpmmmmmmmmmp : List SFact := conclusions (initial 1 ++ pathTUTppmpmmmmmmmmmp) stepsTUTppmpmmmmmmmmmp

theorem traceTUTppmpmmmmmmmmmp_checked : replay (boundsList 1) (initial 1 ++ pathTUTppmpmmmmmmmmmp) stepsTUTppmpmmmmmmmmmp = some tableTUTppmpmmmmmmmmmp := by decide +kernel

def pathTUTppmpmmmmmmmmp : List SFact := [Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true]

def stepsTUTppmpmmmmmmmmp : List Step :=
  [.capacity ⟨(0,1,4),[6],8,Bracket.fact (4,0,8) true⟩ false (628/907),
   .capacity ⟨(0,2,3),[5],8,Bracket.fact (3,0,8) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,2,5,8⟩ (Bracket.fact (4,5,8) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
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
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableTUTppmpmmmmmmmmp : List SFact := conclusions (initial 1 ++ pathTUTppmpmmmmmmmmp) stepsTUTppmpmmmmmmmmp

theorem traceTUTppmpmmmmmmmmp_checked : replay (boundsList 1) (initial 1 ++ pathTUTppmpmmmmmmmmp) stepsTUTppmpmmmmmmmmp = some tableTUTppmpmmmmmmmmp := by decide +kernel

def pathTUTppmpmmmmmmmp : List SFact := [Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) false,Bracket.fact (0,3,5) true]

def stepsTUTppmpmmmmmmmp : List Step :=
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
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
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

def tableTUTppmpmmmmmmmp : List SFact := conclusions (initial 1 ++ pathTUTppmpmmmmmmmp) stepsTUTppmpmmmmmmmp

theorem traceTUTppmpmmmmmmmp_checked : replay (boundsList 1) (initial 1 ++ pathTUTppmpmmmmmmmp) stepsTUTppmpmmmmmmmp = some tableTUTppmpmmmmmmmp := by decide +kernel

def pathTUTppmpmmmmmmpmmmmm : List SFact := [Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false,Bracket.fact (3,6,8) false,Bracket.fact (5,8,9) false,Bracket.fact (6,7,8) false]

def stepsTUTppmpmmmmmmpmmmmm : List Step :=
  [.capacity ⟨(0,2,3),[5],8,Bracket.fact (3,0,8) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,8) false),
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
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .mesh (0,2,4,8,5,6) false,
   .mesh (0,4,2,8,6,5) true,
   .mesh (2,0,4,6,5,8) true,
   .mesh (2,4,0,6,8,5) false,
   .mesh (4,0,2,5,6,8) false,
   .mesh (4,2,0,5,8,6) true]

def tableTUTppmpmmmmmmpmmmmm : List SFact := conclusions (initial 1 ++ pathTUTppmpmmmmmmpmmmmm) stepsTUTppmpmmmmmmpmmmmm

theorem traceTUTppmpmmmmmmpmmmmm_checked : replay (boundsList 1) (initial 1 ++ pathTUTppmpmmmmmmpmmmmm) stepsTUTppmpmmmmmmpmmmmm = some tableTUTppmpmmmmmmpmmmmm := by decide +kernel

def pathTUTppmpmmmmmmpmmmmp : List SFact := [Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false,Bracket.fact (3,6,8) false,Bracket.fact (5,8,9) false,Bracket.fact (6,7,8) true]

def stepsTUTppmpmmmmmmpmmmmp : List Step :=
  [.capacity ⟨(0,2,3),[5],8,Bracket.fact (3,0,8) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,8) false),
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
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .mesh (0,2,4,8,5,6) false,
   .mesh (0,4,2,8,6,5) true,
   .mesh (2,0,4,6,5,8) true,
   .mesh (2,4,0,6,8,5) false,
   .mesh (4,0,2,5,6,8) false,
   .mesh (4,2,0,5,8,6) true]

def tableTUTppmpmmmmmmpmmmmp : List SFact := conclusions (initial 1 ++ pathTUTppmpmmmmmmpmmmmp) stepsTUTppmpmmmmmmpmmmmp

theorem traceTUTppmpmmmmmmpmmmmp_checked : replay (boundsList 1) (initial 1 ++ pathTUTppmpmmmmmmpmmmmp) stepsTUTppmpmmmmmmpmmmmp = some tableTUTppmpmmmmmmpmmmmp := by decide +kernel

def pathTUTppmpmmmmmmpmmmp : List SFact := [Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false,Bracket.fact (3,6,8) false,Bracket.fact (5,8,9) true]

def stepsTUTppmpmmmmmmpmmmp : List Step :=
  [.capacity ⟨(0,2,3),[5],8,Bracket.fact (3,0,8) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,8) false),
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
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,4,8) false),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .mesh (0,2,4,8,5,6) false,
   .mesh (0,4,2,8,6,5) true,
   .mesh (2,0,4,6,5,8) true,
   .mesh (2,4,0,6,8,5) false,
   .mesh (4,0,2,5,6,8) false,
   .mesh (4,2,0,5,8,6) true]

def tableTUTppmpmmmmmmpmmmp : List SFact := conclusions (initial 1 ++ pathTUTppmpmmmmmmpmmmp) stepsTUTppmpmmmmmmpmmmp

theorem traceTUTppmpmmmmmmpmmmp_checked : replay (boundsList 1) (initial 1 ++ pathTUTppmpmmmmmmpmmmp) stepsTUTppmpmmmmmmpmmmp = some tableTUTppmpmmmmmmpmmmp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop
