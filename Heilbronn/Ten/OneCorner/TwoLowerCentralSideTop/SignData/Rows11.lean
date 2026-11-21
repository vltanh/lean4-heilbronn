module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathRTUmmpmmmpmpmp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) false,Bracket.fact (2,4,9) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (0,4,9) false,Bracket.fact (3,6,9) true]

def stepsRTUmmpmmmpmpmp : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,3,8,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,3,9) false),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .mesh (0,1,7,9,6,5) true,
   .mesh (0,7,1,9,5,6) false,
   .mesh (1,0,7,5,6,9) false,
   .mesh (1,7,0,5,9,6) true,
   .mesh (7,0,1,6,5,9) true,
   .mesh (7,1,0,6,9,5) false]

def tableRTUmmpmmmpmpmp : List SFact := conclusions (initial 2 ++ pathRTUmmpmmmpmpmp) stepsRTUmmpmmmpmpmp

theorem traceRTUmmpmmmpmpmp_checked : replay (boundsList 2) (initial 2 ++ pathRTUmmpmmmpmpmp) stepsRTUmmpmmmpmpmp = some tableRTUmmpmmmpmpmp := by decide +kernel

def pathRTUmmpmmmpmpp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) false,Bracket.fact (2,4,9) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (0,4,9) true]

def stepsRTUmmpmmmpmpp : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,4,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,3,9) false),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,5,9⟩ (Bracket.fact (4,5,9) false),
   .plucker ⟨4,0,1,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,0,1,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .mesh (0,1,7,9,6,5) true,
   .mesh (0,7,1,9,5,6) false,
   .mesh (1,0,7,5,6,9) false,
   .mesh (1,7,0,5,9,6) true,
   .mesh (7,0,1,6,5,9) true,
   .mesh (7,1,0,6,9,5) false]

def tableRTUmmpmmmpmpp : List SFact := conclusions (initial 2 ++ pathRTUmmpmmmpmpp) stepsRTUmmpmmmpmpp

theorem traceRTUmmpmmmpmpp_checked : replay (boundsList 2) (initial 2 ++ pathRTUmmpmmmpmpp) stepsRTUmmpmmmpmpp = some tableRTUmmpmmmpmpp := by decide +kernel

def pathRTUmmpmmmpp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) false,Bracket.fact (2,4,9) true,Bracket.fact (0,3,5) true]

def stepsRTUmmpmmmpp : List Step :=
  [.plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,3,8,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,3,9) false),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,2,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,1,2,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,3,9⟩ (Bracket.fact (5,3,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .mesh (0,1,3,9,6,5) true,
   .mesh (0,3,1,9,5,6) false,
   .mesh (1,0,3,5,6,9) false,
   .mesh (1,3,0,5,9,6) true,
   .mesh (3,0,1,6,5,9) true,
   .mesh (3,1,0,6,9,5) false,
   .mesh (0,1,7,9,6,5) true,
   .mesh (0,7,1,9,5,6) false,
   .mesh (1,0,7,5,6,9) false,
   .mesh (1,7,0,5,9,6) true,
   .mesh (7,0,1,6,5,9) true,
   .mesh (7,1,0,6,9,5) false]

def tableRTUmmpmmmpp : List SFact := conclusions (initial 2 ++ pathRTUmmpmmmpp) stepsRTUmmpmmmpp

theorem traceRTUmmpmmmpp_checked : replay (boundsList 2) (initial 2 ++ pathRTUmmpmmmpp) stepsRTUmmpmmmpp = some tableRTUmmpmmmpp := by decide +kernel

def pathRTUmmpmmpmmmm : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (1,8,9) false,Bracket.fact (1,3,9) false,Bracket.fact (2,4,9) false]

def stepsRTUmmpmmpmmmm : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,8,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,2,9⟩ (Bracket.fact (4,0,9) true),
   .plucker ⟨4,0,2,5,9⟩ (Bracket.fact (4,5,9) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨4,1,2,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨9,0,1,3,5⟩ (Bracket.fact (9,3,5) false)]

def tableRTUmmpmmpmmmm : List SFact := conclusions (initial 2 ++ pathRTUmmpmmpmmmm) stepsRTUmmpmmpmmmm

theorem traceRTUmmpmmpmmmm_checked : replay (boundsList 2) (initial 2 ++ pathRTUmmpmmpmmmm) stepsRTUmmpmmpmmmm = some tableRTUmmpmmpmmmm := by decide +kernel

def pathRTUmmpmmpmmmpmm : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (1,8,9) false,Bracket.fact (1,3,9) false,Bracket.fact (2,4,9) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false]

def stepsRTUmmpmmpmmmpmm : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,8,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,9) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .capacity ⟨(0,4,5),[6],9,Bracket.fact (4,5,9) true⟩ false (101661/147500),
   .mesh (0,2,4,9,5,6) false,
   .mesh (0,4,2,9,6,5) true,
   .mesh (2,0,4,6,5,9) true,
   .mesh (2,4,0,6,9,5) false,
   .mesh (4,0,2,5,6,9) false,
   .mesh (4,2,0,5,9,6) true,
   .mesh (0,4,7,9,6,5) true,
   .mesh (0,7,4,9,5,6) false,
   .mesh (4,0,7,5,6,9) false,
   .mesh (4,7,0,5,9,6) true,
   .mesh (7,0,4,6,5,9) true,
   .mesh (7,4,0,6,9,5) false]

def tableRTUmmpmmpmmmpmm : List SFact := conclusions (initial 2 ++ pathRTUmmpmmpmmmpmm) stepsRTUmmpmmpmmmpmm

theorem traceRTUmmpmmpmmmpmm_checked : replay (boundsList 2) (initial 2 ++ pathRTUmmpmmpmmmpmm) stepsRTUmmpmmpmmmpmm = some tableRTUmmpmmpmmmpmm := by decide +kernel

def pathRTUmmpmmpmmmpmpmmm : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (1,8,9) false,Bracket.fact (1,3,9) false,Bracket.fact (2,4,9) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (0,4,9) false,Bracket.fact (3,6,9) false,Bracket.fact (4,5,9) false]

def stepsRTUmmpmmpmmmpmpmmm : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,3,8,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTUmmpmmpmmmpmpmmm : List SFact := conclusions (initial 2 ++ pathRTUmmpmmpmmmpmpmmm) stepsRTUmmpmmpmmmpmpmmm

theorem traceRTUmmpmmpmmmpmpmmm_checked : replay (boundsList 2) (initial 2 ++ pathRTUmmpmmpmmmpmpmmm) stepsRTUmmpmmpmmmpmpmmm = some tableRTUmmpmmpmmmpmpmmm := by decide +kernel

def pathRTUmmpmmpmmmpmpmmp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) true,Bracket.fact (4,7,9) false,Bracket.fact (1,8,9) false,Bracket.fact (1,3,9) false,Bracket.fact (2,4,9) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (0,4,9) false,Bracket.fact (3,6,9) false,Bracket.fact (4,5,9) true]

def stepsRTUmmpmmpmmmpmpmmp : List Step :=
  [.capacity ⟨(2,4,5),[9],6,Bracket.fact (4,5,6) false⟩ true (881332897/1467182500),
   .plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,3,8,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false)]

def tableRTUmmpmmpmmmpmpmmp : List SFact := conclusions (initial 2 ++ pathRTUmmpmmpmmmpmpmmp) stepsRTUmmpmmpmmmpmpmmp

theorem traceRTUmmpmmpmmmpmpmmp_checked : replay (boundsList 2) (initial 2 ++ pathRTUmmpmmpmmmpmpmmp) stepsRTUmmpmmpmmmpmpmmp = some tableRTUmmpmmpmmmpmpmmp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
