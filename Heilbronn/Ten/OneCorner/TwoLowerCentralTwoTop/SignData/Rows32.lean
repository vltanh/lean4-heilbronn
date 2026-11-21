module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathTUTppmpmmmmmmpmmp : List SFact := [Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false,Bracket.fact (3,6,8) true]

def stepsTUTppmpmmmmmmpmmp : List Step :=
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
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .mesh (0,2,4,8,5,6) false,
   .mesh (0,4,2,8,6,5) true,
   .mesh (2,0,4,6,5,8) true,
   .mesh (2,4,0,6,8,5) false,
   .mesh (4,0,2,5,6,8) false,
   .mesh (4,2,0,5,8,6) true]

def tableTUTppmpmmmmmmpmmp : List SFact := conclusions (initial 1 ++ pathTUTppmpmmmmmmpmmp) stepsTUTppmpmmmmmmpmmp

theorem traceTUTppmpmmmmmmpmmp_checked : replay (boundsList 1) (initial 1 ++ pathTUTppmpmmmmmmpmmp) stepsTUTppmpmmmmmmpmmp = some tableTUTppmpmmmmmmpmmp := by decide +kernel

def pathTUTppmpmmmmmmpmpmm : List SFact := [Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (3,6,8) false,Bracket.fact (4,5,8) false]

def stepsTUTppmpmmmmmmpmpmm : List Step :=
  [.capacity ⟨(0,1,4),[6],8,Bracket.fact (4,0,8) true⟩ false (628/907),
   .capacity ⟨(0,2,3),[5],8,Bracket.fact (3,0,8) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableTUTppmpmmmmmmpmpmm : List SFact := conclusions (initial 1 ++ pathTUTppmpmmmmmmpmpmm) stepsTUTppmpmmmmmmpmpmm

theorem traceTUTppmpmmmmmmpmpmm_checked : replay (boundsList 1) (initial 1 ++ pathTUTppmpmmmmmmpmpmm) stepsTUTppmpmmmmmmpmpmm = some tableTUTppmpmmmmmmpmpmm := by decide +kernel

def pathTUTppmpmmmmmmpmpmpm : List SFact := [Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (3,6,8) false,Bracket.fact (4,5,8) true,Bracket.fact (5,8,9) false]

def stepsTUTppmpmmmmmmpmpmpm : List Step :=
  [.capacity ⟨(0,1,4),[6],8,Bracket.fact (4,0,8) true⟩ false (628/907),
   .capacity ⟨(0,2,3),[5],8,Bracket.fact (3,0,8) false⟩ true (628/907),
   .capacity ⟨(2,4,5),[8],6,Bracket.fact (4,5,6) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,1,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableTUTppmpmmmmmmpmpmpm : List SFact := conclusions (initial 1 ++ pathTUTppmpmmmmmmpmpmpm) stepsTUTppmpmmmmmmpmpmpm

theorem traceTUTppmpmmmmmmpmpmpm_checked : replay (boundsList 1) (initial 1 ++ pathTUTppmpmmmmmmpmpmpm) stepsTUTppmpmmmmmmpmpmpm = some tableTUTppmpmmmmmmpmpmpm := by decide +kernel

def pathTUTppmpmmmmmmpmpmpp : List SFact := [Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (3,6,8) false,Bracket.fact (4,5,8) true,Bracket.fact (5,8,9) true]

def stepsTUTppmpmmmmmmpmpmpp : List Step :=
  [.capacity ⟨(0,1,4),[6],8,Bracket.fact (4,0,8) true⟩ false (628/907),
   .capacity ⟨(0,2,3),[5],8,Bracket.fact (3,0,8) false⟩ true (628/907),
   .capacity ⟨(2,4,5),[8],6,Bracket.fact (4,5,6) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,1,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableTUTppmpmmmmmmpmpmpp : List SFact := conclusions (initial 1 ++ pathTUTppmpmmmmmmpmpmpp) stepsTUTppmpmmmmmmpmpmpp

theorem traceTUTppmpmmmmmmpmpmpp_checked : replay (boundsList 1) (initial 1 ++ pathTUTppmpmmmmmmpmpmpp) stepsTUTppmpmmmmmmpmpmpp = some tableTUTppmpmmmmmmpmpmpp := by decide +kernel

def pathTUTppmpmmmmmmpmpp : List SFact := [Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (3,6,8) true]

def stepsTUTppmpmmmmmmpmpp : List Step :=
  [.capacity ⟨(0,1,4),[6],8,Bracket.fact (4,0,8) true⟩ false (628/907),
   .capacity ⟨(0,2,3),[5],8,Bracket.fact (3,0,8) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false)]

def tableTUTppmpmmmmmmpmpp : List SFact := conclusions (initial 1 ++ pathTUTppmpmmmmmmpmpp) stepsTUTppmpmmmmmmpmpp

theorem traceTUTppmpmmmmmmpmpp_checked : replay (boundsList 1) (initial 1 ++ pathTUTppmpmmmmmmpmpp) stepsTUTppmpmmmmmmpmpp = some tableTUTppmpmmmmmmpmpp := by decide +kernel

def pathTUTppmpmmmmmmppm : List SFact := [Bracket.fact (3,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) false]

def stepsTUTppmpmmmmmmppm : List Step :=
  [.plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,8) false),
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
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,4,8) false),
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
   .mesh (3,1,0,6,8,5) false,
   .mesh (0,2,4,8,5,6) false,
   .mesh (0,4,2,8,6,5) true,
   .mesh (2,0,4,6,5,8) true,
   .mesh (2,4,0,6,8,5) false,
   .mesh (4,0,2,5,6,8) false,
   .mesh (4,2,0,5,8,6) true,
   .mesh (0,3,4,8,5,6) false,
   .mesh (0,4,3,8,6,5) true,
   .mesh (3,0,4,6,5,8) true,
   .mesh (3,4,0,6,8,5) false,
   .mesh (4,0,3,5,6,8) false,
   .mesh (4,3,0,5,8,6) true]

def tableTUTppmpmmmmmmppm : List SFact := conclusions (initial 1 ++ pathTUTppmpmmmmmmppm) stepsTUTppmpmmmmmmppm

theorem traceTUTppmpmmmmmmppm_checked : replay (boundsList 1) (initial 1 ++ pathTUTppmpmmmmmmppm) stepsTUTppmpmmmmmmppm = some tableTUTppmpmmmmmmppm := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop
