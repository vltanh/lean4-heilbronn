module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathUTLmpmmpmmmmppm : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,3,7) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (0,3,7) true,Bracket.fact (3,6,7) false]

def stepsUTLmpmmpmmmmppm : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true),
   .mesh (0,2,9,7,5,6) false,
   .mesh (0,9,2,7,6,5) true,
   .mesh (2,0,9,6,5,7) true,
   .mesh (2,9,0,6,7,5) false,
   .mesh (9,0,2,5,6,7) false,
   .mesh (9,2,0,5,7,6) true]

def tableUTLmpmmpmmmmppm : List SFact := conclusions (initial 3 ++ pathUTLmpmmpmmmmppm) stepsUTLmpmmpmmmmppm

theorem traceUTLmpmmpmmmmppm_checked : replay (boundsList 3) (initial 3 ++ pathUTLmpmmpmmmmppm) stepsUTLmpmmpmmmmppm = some tableUTLmpmmpmmmmppm := by decide +kernel

def pathUTLmpmmpmmmmppp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,3,7) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (0,3,7) true,Bracket.fact (3,6,7) true]

def stepsUTLmpmmpmmmmppp : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true),
   .mesh (0,2,9,7,5,6) false,
   .mesh (0,9,2,7,6,5) true,
   .mesh (2,0,9,6,5,7) true,
   .mesh (2,9,0,6,7,5) false,
   .mesh (9,0,2,5,6,7) false,
   .mesh (9,2,0,5,7,6) true]

def tableUTLmpmmpmmmmppp : List SFact := conclusions (initial 3 ++ pathUTLmpmmpmmmmppp) stepsUTLmpmmpmmmmppp

theorem traceUTLmpmmpmmmmppp_checked : replay (boundsList 3) (initial 3 ++ pathUTLmpmmpmmmmppp) stepsUTLmpmmpmmmmppp = some tableUTLmpmmpmmmmppp := by decide +kernel

def pathUTLmpmmpmmmp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,3,7) false,Bracket.fact (0,3,5) true]

def stepsUTLmpmmpmmmp : List Step :=
  [.plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,2,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true),
   .capacity ⟨(0,3,6),[5],7,Bracket.fact (3,6,7) false⟩ true (101661/147500),
   .mesh (0,1,3,7,6,5) true,
   .mesh (0,3,1,7,5,6) false,
   .mesh (1,0,3,5,6,7) false,
   .mesh (1,3,0,5,7,6) true,
   .mesh (3,0,1,6,5,7) true,
   .mesh (3,1,0,6,7,5) false,
   .mesh (0,2,9,7,5,6) false,
   .mesh (0,9,2,7,6,5) true,
   .mesh (2,0,9,6,5,7) true,
   .mesh (2,9,0,6,7,5) false,
   .mesh (9,0,2,5,6,7) false,
   .mesh (9,2,0,5,7,6) true,
   .mesh (0,3,9,7,5,6) false,
   .mesh (0,9,3,7,6,5) true,
   .mesh (3,0,9,6,5,7) true,
   .mesh (3,9,0,6,7,5) false,
   .mesh (9,0,3,5,6,7) false,
   .mesh (9,3,0,5,7,6) true]

def tableUTLmpmmpmmmp : List SFact := conclusions (initial 3 ++ pathUTLmpmmpmmmp) stepsUTLmpmmpmmmp

theorem traceUTLmpmmpmmmp_checked : replay (boundsList 3) (initial 3 ++ pathUTLmpmmpmmmp) stepsUTLmpmmpmmmp = some tableUTLmpmmpmmmp := by decide +kernel

def pathUTLmpmmpmmp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,3,7) true]

def stepsUTLmpmmpmmp : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,2,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,2,7⟩ (Bracket.fact (3,0,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,1,2,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,3,9⟩ (Bracket.fact (7,3,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true),
   .mesh (0,2,9,7,5,6) false,
   .mesh (0,9,2,7,6,5) true,
   .mesh (2,0,9,6,5,7) true,
   .mesh (2,9,0,6,7,5) false,
   .mesh (9,0,2,5,6,7) false,
   .mesh (9,2,0,5,7,6) true]

def tableUTLmpmmpmmp : List SFact := conclusions (initial 3 ++ pathUTLmpmmpmmp) stepsUTLmpmmpmmp

theorem traceUTLmpmmpmmp_checked : replay (boundsList 3) (initial 3 ++ pathUTLmpmmpmmp) stepsUTLmpmmpmmp = some tableUTLmpmmpmmp := by decide +kernel

def pathUTLmpmmpmpmmm : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) true,Bracket.fact (3,7,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) false]

def stepsUTLmpmmpmpmmm : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,2,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,1,2,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableUTLmpmmpmpmmm : List SFact := conclusions (initial 3 ++ pathUTLmpmmpmpmmm) stepsUTLmpmmpmpmmm

theorem traceUTLmpmmpmpmmm_checked : replay (boundsList 3) (initial 3 ++ pathUTLmpmmpmpmmm) stepsUTLmpmmpmpmmm = some tableUTLmpmmpmpmmm := by decide +kernel

def pathUTLmpmmpmpmmpmm : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) true,Bracket.fact (3,7,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false]

def stepsUTLmpmmpmpmmpmm : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,1,2,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,2,8,9⟩ (Bracket.fact (7,8,9) true),
   .mesh (0,2,4,7,5,6) false,
   .mesh (0,4,2,7,6,5) true,
   .mesh (2,0,4,6,5,7) true,
   .mesh (2,4,0,6,7,5) false,
   .mesh (4,0,2,5,6,7) false,
   .mesh (4,2,0,5,7,6) true]

def tableUTLmpmmpmpmmpmm : List SFact := conclusions (initial 3 ++ pathUTLmpmmpmpmmpmm) stepsUTLmpmmpmpmmpmm

theorem traceUTLmpmmpmpmmpmm_checked : replay (boundsList 3) (initial 3 ++ pathUTLmpmmpmpmmpmm) stepsUTLmpmmpmpmmpmm = some tableUTLmpmmpmpmmpmm := by decide +kernel

def pathUTLmpmmpmpmmpmpm : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) true,Bracket.fact (3,7,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (0,3,7) false]

def stepsUTLmpmmpmpmmpmpm : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,4,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,2,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,2,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableUTLmpmmpmpmmpmpm : List SFact := conclusions (initial 3 ++ pathUTLmpmmpmpmmpmpm) stepsUTLmpmmpmpmmpmpm

theorem traceUTLmpmmpmpmmpmpm_checked : replay (boundsList 3) (initial 3 ++ pathUTLmpmmpmpmmpmpm) stepsUTLmpmmpmpmmpmpm = some tableUTLmpmmpmpmmpmpm := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
