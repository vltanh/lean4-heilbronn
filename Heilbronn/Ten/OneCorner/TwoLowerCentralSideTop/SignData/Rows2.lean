module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathRUTmmpmmmmpmppppm : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (0,3,8) true,Bracket.fact (3,6,8) true,Bracket.fact (4,5,8) true,Bracket.fact (5,8,9) false]

def stepsRUTmmpmmmmpmppppm : List Step :=
  [.capacity ⟨(2,4,5),[8],6,Bracket.fact (4,5,6) false⟩ true (881332897/1467182500),
   .plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,3,8) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,1,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .mesh (0,1,7,8,6,5) true,
   .mesh (0,7,1,8,5,6) false,
   .mesh (1,0,7,5,6,8) false,
   .mesh (1,7,0,5,8,6) true,
   .mesh (7,0,1,6,5,8) true,
   .mesh (7,1,0,6,8,5) false]

def tableRUTmmpmmmmpmppppm : List SFact := conclusions (initial 1 ++ pathRUTmmpmmmmpmppppm) stepsRUTmmpmmmmpmppppm

theorem traceRUTmmpmmmmpmppppm_checked : replay (boundsList 1) (initial 1 ++ pathRUTmmpmmmmpmppppm) stepsRUTmmpmmmmpmppppm = some tableRUTmmpmmmmpmppppm := by decide +kernel

def pathRUTmmpmmmmpmppppp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (0,3,8) true,Bracket.fact (3,6,8) true,Bracket.fact (4,5,8) true,Bracket.fact (5,8,9) true]

def stepsRUTmmpmmmmpmppppp : List Step :=
  [.capacity ⟨(2,4,5),[8],6,Bracket.fact (4,5,6) false⟩ true (881332897/1467182500),
   .capacity ⟨(2,5,9),[8],6,Bracket.fact (5,9,6) true⟩ false (39687/59000),
   .plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,3,8) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,1,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .mesh (0,1,7,8,6,5) true,
   .mesh (0,7,1,8,5,6) false,
   .mesh (1,0,7,5,6,8) false,
   .mesh (1,7,0,5,8,6) true,
   .mesh (7,0,1,6,5,8) true,
   .mesh (7,1,0,6,8,5) false]

def tableRUTmmpmmmmpmppppp : List SFact := conclusions (initial 1 ++ pathRUTmmpmmmmpmppppp) stepsRUTmmpmmmmpmppppp

theorem traceRUTmmpmmmmpmppppp_checked : replay (boundsList 1) (initial 1 ++ pathRUTmmpmmmmpmppppp) stepsRUTmmpmmmmpmppppp = some tableRUTmmpmmmmpmppppp := by decide +kernel

def pathRUTmmpmmmmpp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) true]

def stepsRUTmmpmmmmpp : List Step :=
  [.plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,2,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,3,8) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨5,0,1,3,8⟩ (Bracket.fact (5,3,8) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,4,6⟩ (Bracket.fact (8,4,6) true),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .mesh (0,1,3,8,6,5) true,
   .mesh (0,3,1,8,5,6) false,
   .mesh (1,0,3,5,6,8) false,
   .mesh (1,3,0,5,8,6) true,
   .mesh (3,0,1,6,5,8) true,
   .mesh (3,1,0,6,8,5) false,
   .mesh (0,1,7,8,6,5) true,
   .mesh (0,7,1,8,5,6) false,
   .mesh (1,0,7,5,6,8) false,
   .mesh (1,7,0,5,8,6) true,
   .mesh (7,0,1,6,5,8) true,
   .mesh (7,1,0,6,8,5) false]

def tableRUTmmpmmmmpp : List SFact := conclusions (initial 1 ++ pathRUTmmpmmmmpp) stepsRUTmmpmmmmpp

theorem traceRUTmmpmmmmpp_checked : replay (boundsList 1) (initial 1 ++ pathRUTmmpmmmmpp) stepsRUTmmpmmmmpp = some tableRUTmmpmmmmpp := by decide +kernel

def pathRUTmmpmmmp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) true]

def stepsRUTmmpmmmp : List Step :=
  [.plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,2,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,3,8) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,4,8) false),
   .plucker ⟨3,1,2,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,1,2,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,2,5,8⟩ (Bracket.fact (4,5,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,1,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,4,8) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .mesh (0,1,7,8,6,5) true,
   .mesh (0,7,1,8,5,6) false,
   .mesh (1,0,7,5,6,8) false,
   .mesh (1,7,0,5,8,6) true,
   .mesh (7,0,1,6,5,8) true,
   .mesh (7,1,0,6,8,5) false]

def tableRUTmmpmmmp : List SFact := conclusions (initial 1 ++ pathRUTmmpmmmp) stepsRUTmmpmmmp

theorem traceRUTmmpmmmp_checked : replay (boundsList 1) (initial 1 ++ pathRUTmmpmmmp) stepsRUTmmpmmmp = some tableRUTmmpmmmp := by decide +kernel

def pathRUTmmpmmpmmmmmm : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false]

def stepsRUTmmpmmpmmmmmm : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,1,2,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,1,2,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,2,5,8⟩ (Bracket.fact (4,5,8) true),
   .plucker ⟨4,0,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .mesh (0,4,7,8,6,5) true,
   .mesh (0,7,4,8,5,6) false,
   .mesh (4,0,7,5,6,8) false,
   .mesh (4,7,0,5,8,6) true,
   .mesh (7,0,4,6,5,8) true,
   .mesh (7,4,0,6,8,5) false]

def tableRUTmmpmmpmmmmmm : List SFact := conclusions (initial 1 ++ pathRUTmmpmmpmmmmmm) stepsRUTmmpmmpmmmmmm

theorem traceRUTmmpmmpmmmmmm_checked : replay (boundsList 1) (initial 1 ++ pathRUTmmpmmpmmmmmm) stepsRUTmmpmmpmmmmmm = some tableRUTmmpmmpmmmmmm := by decide +kernel

def pathRUTmmpmmpmmmmmp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true]

def stepsRUTmmpmmpmmmmmp : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,1,2,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,1,2,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,2,5,8⟩ (Bracket.fact (4,5,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableRUTmmpmmpmmmmmp : List SFact := conclusions (initial 1 ++ pathRUTmmpmmpmmmmmp) stepsRUTmmpmmpmmmmmp

theorem traceRUTmmpmmpmmmmmp_checked : replay (boundsList 1) (initial 1 ++ pathRUTmmpmmpmmmmmp) stepsRUTmmpmmpmmmmmp = some tableRUTmmpmmpmmmmmp := by decide +kernel

def pathRUTmmpmmpmmmmp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) true,Bracket.fact (4,7,8) false,Bracket.fact (2,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) false,Bracket.fact (0,3,5) true]

def stepsRUTmmpmmpmmmmp : List Step :=
  [.plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,2,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,2,5,8⟩ (Bracket.fact (4,5,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,1,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨5,0,1,3,8⟩ (Bracket.fact (5,3,8) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .mesh (0,1,3,8,6,5) true,
   .mesh (0,3,1,8,5,6) false,
   .mesh (1,0,3,5,6,8) false,
   .mesh (1,3,0,5,8,6) true,
   .mesh (3,0,1,6,5,8) true,
   .mesh (3,1,0,6,8,5) false]

def tableRUTmmpmmpmmmmp : List SFact := conclusions (initial 1 ++ pathRUTmmpmmpmmmmp) stepsRUTmmpmmpmmmmp

theorem traceRUTmmpmmpmmmmp_checked : replay (boundsList 1) (initial 1 ++ pathRUTmmpmmpmmmmp) stepsRUTmmpmmpmmmmp = some tableRUTmmpmmpmmmmp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
