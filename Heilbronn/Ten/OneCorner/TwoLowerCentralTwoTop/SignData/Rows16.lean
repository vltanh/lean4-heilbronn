module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathUTTppmmpmmmmmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true]

def stepsUTTppmmpmmmmmp : List Step :=
  [.plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨3,1,2,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,1,2,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,2,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableUTTppmmpmmmmmp : List SFact := conclusions (initial 0 ++ pathUTTppmmpmmmmmp) stepsUTTppmmpmmmmmp

theorem traceUTTppmmpmmmmmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTppmmpmmmmmp) stepsUTTppmmpmmmmmp = some tableUTTppmmpmmmmmp := by decide +kernel

def pathUTTppmmpmmmmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,3,7) true]

def stepsUTTppmmpmmmmp : List Step :=
  [.plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨3,0,1,2,7⟩ (Bracket.fact (3,0,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨3,1,2,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,0,3) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,2,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableUTTppmmpmmmmp : List SFact := conclusions (initial 0 ++ pathUTTppmmpmmmmp) stepsUTTppmmpmmmmp

theorem traceUTTppmmpmmmmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTppmmpmmmmp) stepsUTTppmmpmmmmp = some tableUTTppmmpmmmmp := by decide +kernel

def pathUTTppmmpmmmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) true]

def stepsUTTppmmpmmmp : List Step :=
  [.plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) false),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,2,4,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false)]

def tableUTTppmmpmmmp : List SFact := conclusions (initial 0 ++ pathUTTppmmpmmmp) stepsUTTppmmpmmmp

theorem traceUTTppmmpmmmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTppmmpmmmp) stepsUTTppmmpmmmp = some tableUTTppmmpmmmp := by decide +kernel

def pathUTTppmmpmmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) true]

def stepsUTTppmmpmmp : List Step :=
  [.plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) false),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,2,4,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) false),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) true)]

def tableUTTppmmpmmp : List SFact := conclusions (initial 0 ++ pathUTTppmmpmmp) stepsUTTppmmpmmp

theorem traceUTTppmmpmmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTppmmpmmp) stepsUTTppmmpmmp = some tableUTTppmmpmmp := by decide +kernel

def pathUTTppmmpmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true]

def stepsUTTppmmpmp : List Step :=
  [.plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,2,4,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableUTTppmmpmp : List SFact := conclusions (initial 0 ++ pathUTTppmmpmp) stepsUTTppmmpmp

theorem traceUTTppmmpmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTppmmpmp) stepsUTTppmmpmp = some tableUTTppmmpmp := by decide +kernel

def pathUTTppmmpp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) true]

def stepsUTTppmmpp : List Step :=
  [.plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,6,8,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,2,4,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,2,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableUTTppmmpp : List SFact := conclusions (initial 0 ++ pathUTTppmmpp) stepsUTTppmmpp

theorem traceUTTppmmpp_checked : replay (boundsList 0) (initial 0 ++ pathUTTppmmpp) stepsUTTppmmpp = some tableUTTppmmpp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop
