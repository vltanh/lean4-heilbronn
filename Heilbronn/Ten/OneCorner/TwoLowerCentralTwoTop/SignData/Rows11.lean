module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathUTTpmpmmmmmm : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,8,9) false]

def stepsUTTpmpmmmmmm : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,6,9) false),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,2,4,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) true),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableUTTpmpmmmmmm : List SFact := conclusions (initial 0 ++ pathUTTpmpmmmmmm) stepsUTTpmpmmmmmm

theorem traceUTTpmpmmmmmm_checked : replay (boundsList 0) (initial 0 ++ pathUTTpmpmmmmmm) stepsUTTpmpmmmmmm = some tableUTTpmpmmmmmm := by decide +kernel

def pathUTTpmpmmmmmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,8,9) true]

def stepsUTTpmpmmmmmp : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,6,9) false),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,2,4,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) true),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableUTTpmpmmmmmp : List SFact := conclusions (initial 0 ++ pathUTTpmpmmmmmp) stepsUTTpmpmmmmmp

theorem traceUTTpmpmmmmmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTpmpmmmmmp) stepsUTTpmpmmmmmp = some tableUTTpmpmmmmmp := by decide +kernel

def pathUTTpmpmmmmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) true]

def stepsUTTpmpmmmmp : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,6,9) false),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) false),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,2,4,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableUTTpmpmmmmp : List SFact := conclusions (initial 0 ++ pathUTTpmpmmmmp) stepsUTTpmpmmmmp

theorem traceUTTpmpmmmmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTpmpmmmmp) stepsUTTpmpmmmmp = some tableUTTpmpmmmmp := by decide +kernel

def pathUTTpmpmmmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) false,Bracket.fact (2,7,8) true]

def stepsUTTpmpmmmp : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,6,9) false),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) false),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,2,4,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) false),
   .interpolate ⟨9,(0,4,8),2,7,true⟩]

def tableUTTpmpmmmp : List SFact := conclusions (initial 0 ++ pathUTTpmpmmmp) stepsUTTpmpmmmp

theorem traceUTTpmpmmmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTpmpmmmp) stepsUTTpmpmmmp = some tableUTTpmpmmmp := by decide +kernel

def pathUTTpmpmmpmmm : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false]

def stepsUTTpmpmmpmmm : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,2,4,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) true),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableUTTpmpmmpmmm : List SFact := conclusions (initial 0 ++ pathUTTpmpmmpmmm) stepsUTTpmpmmpmmm

theorem traceUTTpmpmmpmmm_checked : replay (boundsList 0) (initial 0 ++ pathUTTpmpmmpmmm) stepsUTTpmpmmpmmm = some tableUTTpmpmmpmmm := by decide +kernel

def pathUTTpmpmmpmmpm : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) true,Bracket.fact (1,8,9) false]

def stepsUTTpmpmmpmmpm : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) false),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,2,4,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,8,9⟩ (Bracket.fact (7,8,9) true),
   .mesh (0,1,8,9,6,5) true,
   .mesh (0,8,1,9,5,6) false,
   .mesh (1,0,8,5,6,9) false,
   .mesh (1,8,0,5,9,6) true,
   .mesh (8,0,1,6,5,9) true,
   .mesh (8,1,0,6,9,5) false]

def tableUTTpmpmmpmmpm : List SFact := conclusions (initial 0 ++ pathUTTpmpmmpmmpm) stepsUTTpmpmmpmmpm

theorem traceUTTpmpmmpmmpm_checked : replay (boundsList 0) (initial 0 ++ pathUTTpmpmmpmmpm) stepsUTTpmpmmpmmpm = some tableUTTpmpmmpmmpm := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop
