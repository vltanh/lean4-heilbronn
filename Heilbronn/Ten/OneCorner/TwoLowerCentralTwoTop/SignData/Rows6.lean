module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathUTTpmmmpmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true]

def stepsUTTpmmmpmp : List Step :=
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
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableUTTpmmmpmp : List SFact := conclusions (initial 0 ++ pathUTTpmmmpmp) stepsUTTpmmmpmp

theorem traceUTTpmmmpmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTpmmmpmp) stepsUTTpmmmpmp = some tableUTTpmmmpmp := by decide +kernel

def pathUTTpmmmpp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) true]

def stepsUTTpmmmpp : List Step :=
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
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,2,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableUTTpmmmpp : List SFact := conclusions (initial 0 ++ pathUTTpmmmpp) stepsUTTpmmmpp

theorem traceUTTpmmmpp_checked : replay (boundsList 0) (initial 0 ++ pathUTTpmmmpp) stepsUTTpmmmpp = some tableUTTpmmmpp := by decide +kernel

def pathUTTpmmpmmmmmmmmmmmmm : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false,Bracket.fact (3,6,7) false,Bracket.fact (5,7,8) false,Bracket.fact (5,7,9) false]

def stepsUTTpmmpmmmmmmmmmmmmm : List Step :=
  [.capacity ⟨(0,2,3),[5],7,Bracket.fact (3,0,7) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableUTTpmmpmmmmmmmmmmmmm : List SFact := conclusions (initial 0 ++ pathUTTpmmpmmmmmmmmmmmmm) stepsUTTpmmpmmmmmmmmmmmmm

theorem traceUTTpmmpmmmmmmmmmmmmm_checked : replay (boundsList 0) (initial 0 ++ pathUTTpmmpmmmmmmmmmmmmm) stepsUTTpmmpmmmmmmmmmmmmm = some tableUTTpmmpmmmmmmmmmmmmm := by decide +kernel

def pathUTTpmmpmmmmmmmmmmmmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false,Bracket.fact (3,6,7) false,Bracket.fact (5,7,8) false,Bracket.fact (5,7,9) true]

def stepsUTTpmmpmmmmmmmmmmmmp : List Step :=
  [.capacity ⟨(0,2,3),[5],7,Bracket.fact (3,0,7) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,7,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,5,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,2,9) false)]

def tableUTTpmmpmmmmmmmmmmmmp : List SFact := conclusions (initial 0 ++ pathUTTpmmpmmmmmmmmmmmmp) stepsUTTpmmpmmmmmmmmmmmmp

theorem traceUTTpmmpmmmmmmmmmmmmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTpmmpmmmmmmmmmmmmp) stepsUTTpmmpmmmmmmmmmmmmp = some tableUTTpmmpmmmmmmmmmmmmp := by decide +kernel

def pathUTTpmmpmmmmmmmmmmmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false,Bracket.fact (3,6,7) false,Bracket.fact (5,7,8) true]

def stepsUTTpmmpmmmmmmmmmmmp : List Step :=
  [.capacity ⟨(0,2,3),[5],7,Bracket.fact (3,0,7) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) false),
   .interpolate ⟨7,(2,5,8),5,9,false⟩]

def tableUTTpmmpmmmmmmmmmmmp : List SFact := conclusions (initial 0 ++ pathUTTpmmpmmmmmmmmmmmp) stepsUTTpmmpmmmmmmmmmmmp

theorem traceUTTpmmpmmmmmmmmmmmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTpmmpmmmmmmmmmmmp) stepsUTTpmmpmmmmmmmmmmmp = some tableUTTpmmpmmmmmmmmmmmp := by decide +kernel

def pathUTTpmmpmmmmmmmmmmpm : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false,Bracket.fact (3,6,7) true,Bracket.fact (5,7,8) false]

def stepsUTTpmmpmmmmmmmmmmpm : List Step :=
  [.capacity ⟨(0,2,3),[5],7,Bracket.fact (3,0,7) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableUTTpmmpmmmmmmmmmmpm : List SFact := conclusions (initial 0 ++ pathUTTpmmpmmmmmmmmmmpm) stepsUTTpmmpmmmmmmmmmmpm

theorem traceUTTpmmpmmmmmmmmmmpm_checked : replay (boundsList 0) (initial 0 ++ pathUTTpmmpmmmmmmmmmmpm) stepsUTTpmmpmmmmmmmmmmpm = some tableUTTpmmpmmmmmmmmmmpm := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop
