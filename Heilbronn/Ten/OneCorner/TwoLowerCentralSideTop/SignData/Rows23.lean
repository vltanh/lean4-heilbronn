module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathTULmpmmm : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false]

def stepsTULmpmmm : List Step :=
  [.capacity ⟨(0,1,9),[6],5,Bracket.fact (9,0,5) true⟩ false (3239749/6167600),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,1,3,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,3,5⟩ (Bracket.fact (8,3,5) false)]

def tableTULmpmmm : List SFact := conclusions (initial 4 ++ pathTULmpmmm) stepsTULmpmmm

theorem traceTULmpmmm_checked : replay (boundsList 4) (initial 4 ++ pathTULmpmmm) stepsTULmpmmm = some tableTULmpmmm := by decide +kernel

def pathTULmpmmpmmmmm : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false]

def stepsTULmpmmpmmmmm : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,4,8) true),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .mesh (0,2,4,8,5,6) false,
   .mesh (0,4,2,8,6,5) true,
   .mesh (2,0,4,6,5,8) true,
   .mesh (2,4,0,6,8,5) false,
   .mesh (4,0,2,5,6,8) false,
   .mesh (4,2,0,5,8,6) true,
   .mesh (0,2,9,8,5,6) false,
   .mesh (0,9,2,8,6,5) true,
   .mesh (2,0,9,6,5,8) true,
   .mesh (2,9,0,6,8,5) false,
   .mesh (9,0,2,5,6,8) false,
   .mesh (9,2,0,5,8,6) true]

def tableTULmpmmpmmmmm : List SFact := conclusions (initial 4 ++ pathTULmpmmpmmmmm) stepsTULmpmmpmmmmm

theorem traceTULmpmmpmmmmm_checked : replay (boundsList 4) (initial 4 ++ pathTULmpmmpmmmmm) stepsTULmpmmpmmmmm = some tableTULmpmmpmmmmm := by decide +kernel

def pathTULmpmmpmmmmpmmmm : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (0,4,8) false,Bracket.fact (3,6,8) false,Bracket.fact (4,5,8) false,Bracket.fact (6,7,8) false]

def stepsTULmpmmpmmmmpmmmm : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,4,8) true),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .mesh (0,2,9,8,5,6) false,
   .mesh (0,9,2,8,6,5) true,
   .mesh (2,0,9,6,5,8) true,
   .mesh (2,9,0,6,8,5) false,
   .mesh (9,0,2,5,6,8) false,
   .mesh (9,2,0,5,8,6) true]

def tableTULmpmmpmmmmpmmmm : List SFact := conclusions (initial 4 ++ pathTULmpmmpmmmmpmmmm) stepsTULmpmmpmmmmpmmmm

theorem traceTULmpmmpmmmmpmmmm_checked : replay (boundsList 4) (initial 4 ++ pathTULmpmmpmmmmpmmmm) stepsTULmpmmpmmmmpmmmm = some tableTULmpmmpmmmmpmmmm := by decide +kernel

def pathTULmpmmpmmmmpmmmp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (0,4,8) false,Bracket.fact (3,6,8) false,Bracket.fact (4,5,8) false,Bracket.fact (6,7,8) true]

def stepsTULmpmmpmmmmpmmmp : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,4,8) true),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .mesh (0,2,9,8,5,6) false,
   .mesh (0,9,2,8,6,5) true,
   .mesh (2,0,9,6,5,8) true,
   .mesh (2,9,0,6,8,5) false,
   .mesh (9,0,2,5,6,8) false,
   .mesh (9,2,0,5,8,6) true]

def tableTULmpmmpmmmmpmmmp : List SFact := conclusions (initial 4 ++ pathTULmpmmpmmmmpmmmp) stepsTULmpmmpmmmmpmmmp

theorem traceTULmpmmpmmmmpmmmp_checked : replay (boundsList 4) (initial 4 ++ pathTULmpmmpmmmmpmmmp) stepsTULmpmmpmmmmpmmmp = some tableTULmpmmpmmmmpmmmp := by decide +kernel

def pathTULmpmmpmmmmpmmp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (0,4,8) false,Bracket.fact (3,6,8) false,Bracket.fact (4,5,8) true]

def stepsTULmpmmpmmmmpmmp : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,4,8) true),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .mesh (0,2,9,8,5,6) false,
   .mesh (0,9,2,8,6,5) true,
   .mesh (2,0,9,6,5,8) true,
   .mesh (2,9,0,6,8,5) false,
   .mesh (9,0,2,5,6,8) false,
   .mesh (9,2,0,5,8,6) true]

def tableTULmpmmpmmmmpmmp : List SFact := conclusions (initial 4 ++ pathTULmpmmpmmmmpmmp) stepsTULmpmmpmmmmpmmp

theorem traceTULmpmmpmmmmpmmp_checked : replay (boundsList 4) (initial 4 ++ pathTULmpmmpmmmmpmmp) stepsTULmpmmpmmmmpmmp = some tableTULmpmmpmmmmpmmp := by decide +kernel

def pathTULmpmmpmmmmpmp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (0,4,8) false,Bracket.fact (3,6,8) true]

def stepsTULmpmmpmmmmpmp : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,4,8) true),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .mesh (0,2,9,8,5,6) false,
   .mesh (0,9,2,8,6,5) true,
   .mesh (2,0,9,6,5,8) true,
   .mesh (2,9,0,6,8,5) false,
   .mesh (9,0,2,5,6,8) false,
   .mesh (9,2,0,5,8,6) true]

def tableTULmpmmpmmmmpmp : List SFact := conclusions (initial 4 ++ pathTULmpmmpmmmmpmp) stepsTULmpmmpmmmmpmp

theorem traceTULmpmmpmmmmpmp_checked : replay (boundsList 4) (initial 4 ++ pathTULmpmmpmmmmpmp) stepsTULmpmmpmmmmpmp = some tableTULmpmmpmmmmpmp := by decide +kernel

def pathTULmpmmpmmmmpp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (0,4,8) true]

def stepsTULmpmmpmmmmpp : List Step :=
  [.capacity ⟨(0,1,4),[6,8],5,Bracket.fact (4,0,5) true⟩ false (72039/90700),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,4,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,4,8) true),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,5,8⟩ (Bracket.fact (4,5,8) false),
   .plucker ⟨4,0,1,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,1,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableTULmpmmpmmmmpp : List SFact := conclusions (initial 4 ++ pathTULmpmmpmmmmpp) stepsTULmpmmpmmmmpp

theorem traceTULmpmmpmmmmpp_checked : replay (boundsList 4) (initial 4 ++ pathTULmpmmpmmmmpp) stepsTULmpmmpmmmmpp = some tableTULmpmmpmmmmpp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
