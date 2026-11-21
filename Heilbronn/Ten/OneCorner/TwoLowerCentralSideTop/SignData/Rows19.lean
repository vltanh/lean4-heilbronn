module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathUTLmpmmpmpppp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) true,Bracket.fact (3,7,9) true,Bracket.fact (2,4,7) true,Bracket.fact (0,3,5) true]

def stepsUTLmpmmpmpppp : List Step :=
  [.plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,2,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,1,7) false),
   .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,0,5,7,9⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,6,7,9⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,2,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableUTLmpmmpmpppp : List SFact := conclusions (initial 3 ++ pathUTLmpmmpmpppp) stepsUTLmpmmpmpppp

theorem traceUTLmpmmpmpppp_checked : replay (boundsList 3) (initial 3 ++ pathUTLmpmmpmpppp) stepsUTLmpmmpmpppp = some tableUTLmpmmpmpppp := by decide +kernel

def pathUTLmpmmpp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (2,7,8) true]

def stepsUTLmpmmpp : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,2,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) false),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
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
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableUTLmpmmpp : List SFact := conclusions (initial 3 ++ pathUTLmpmmpp) stepsUTLmpmmpp

theorem traceUTLmpmmpp_checked : replay (boundsList 3) (initial 3 ++ pathUTLmpmmpp) stepsUTLmpmmpp = some tableUTLmpmmpp := by decide +kernel

def pathUTLmpmp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) true]

def stepsUTLmpmp : List Step :=
  [.plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,2,4,5,6⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableUTLmpmp : List SFact := conclusions (initial 3 ++ pathUTLmpmp) stepsUTLmpmp

theorem traceUTLmpmp_checked : replay (boundsList 3) (initial 3 ++ pathUTLmpmp) stepsUTLmpmp = some tableUTLmpmp := by decide +kernel

def pathUTLmpp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) true]

def stepsUTLmpp : List Step :=
  [.plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,6,8) true),
   .plucker ⟨0,1,6,7,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨0,2,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,2,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableUTLmpp : List SFact := conclusions (initial 3 ++ pathUTLmpp) stepsUTLmpp

theorem traceUTLmpp_checked : replay (boundsList 3) (initial 3 ++ pathUTLmpp) stepsUTLmpp = some tableUTLmpp := by decide +kernel

def pathUTLpmmm : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) false]

def stepsUTLpmmm : List Step :=
  [.capacity ⟨(0,1,9),[5],6,Bracket.fact (9,0,6) true⟩ false (3239749/6167600),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,4,5) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false)]

def tableUTLpmmm : List SFact := conclusions (initial 3 ++ pathUTLpmmm) stepsUTLpmmm

theorem traceUTLpmmm_checked : replay (boundsList 3) (initial 3 ++ pathUTLpmmm) stepsUTLpmmm = some tableUTLpmmm := by decide +kernel

def pathUTLpmmpm : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) false]

def stepsUTLpmmpm : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,4,5⟩ (Bracket.fact (7,4,5) true),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableUTLpmmpm : List SFact := conclusions (initial 3 ++ pathUTLpmmpm) stepsUTLpmmpm

theorem traceUTLpmmpm_checked : replay (boundsList 3) (initial 3 ++ pathUTLpmmpm) stepsUTLpmmpm = some tableUTLpmmpm := by decide +kernel

def pathUTLpmmpp : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) true]

def stepsUTLpmmpp : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨0,2,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,4,5⟩ (Bracket.fact (7,4,5) true),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) true),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableUTLpmmpp : List SFact := conclusions (initial 3 ++ pathUTLpmmpp) stepsUTLpmmpp

theorem traceUTLpmmpp_checked : replay (boundsList 3) (initial 3 ++ pathUTLpmmpp) stepsUTLpmmpp = some tableUTLpmmpp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
