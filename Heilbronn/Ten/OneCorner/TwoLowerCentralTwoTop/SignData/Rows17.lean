module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathUTTppmpmmmmmmmmmmmm : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false,Bracket.fact (3,6,7) false,Bracket.fact (5,7,8) false,Bracket.fact (5,7,9) false]

def stepsUTTppmpmmmmmmmmmmmm : List Step :=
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
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,2,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableUTTppmpmmmmmmmmmmmm : List SFact := conclusions (initial 0 ++ pathUTTppmpmmmmmmmmmmmm) stepsUTTppmpmmmmmmmmmmmm

theorem traceUTTppmpmmmmmmmmmmmm_checked : replay (boundsList 0) (initial 0 ++ pathUTTppmpmmmmmmmmmmmm) stepsUTTppmpmmmmmmmmmmmm = some tableUTTppmpmmmmmmmmmmmm := by decide +kernel

def pathUTTppmpmmmmmmmmmmmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false,Bracket.fact (3,6,7) false,Bracket.fact (5,7,8) false,Bracket.fact (5,7,9) true]

def stepsUTTppmpmmmmmmmmmmmp : List Step :=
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
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false)]

def tableUTTppmpmmmmmmmmmmmp : List SFact := conclusions (initial 0 ++ pathUTTppmpmmmmmmmmmmmp) stepsUTTppmpmmmmmmmmmmmp

theorem traceUTTppmpmmmmmmmmmmmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTppmpmmmmmmmmmmmp) stepsUTTppmpmmmmmmmmmmmp = some tableUTTppmpmmmmmmmmmmmp := by decide +kernel

def pathUTTppmpmmmmmmmmmmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false,Bracket.fact (3,6,7) false,Bracket.fact (5,7,8) true]

def stepsUTTppmpmmmmmmmmmmp : List Step :=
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
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,2,7,9⟩ (Bracket.fact (8,7,9) false),
   .interpolate ⟨7,(2,5,8),5,9,false⟩]

def tableUTTppmpmmmmmmmmmmp : List SFact := conclusions (initial 0 ++ pathUTTppmpmmmmmmmmmmp) stepsUTTppmpmmmmmmmmmmp

theorem traceUTTppmpmmmmmmmmmmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTppmpmmmmmmmmmmp) stepsUTTppmpmmmmmmmmmmp = some tableUTTppmpmmmmmmmmmmp := by decide +kernel

def pathUTTppmpmmmmmmmmmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false,Bracket.fact (3,6,7) true]

def stepsUTTppmpmmmmmmmmmp : List Step :=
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
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,2,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableUTTppmpmmmmmmmmmp : List SFact := conclusions (initial 0 ++ pathUTTppmpmmmmmmmmmp) stepsUTTppmpmmmmmmmmmp

theorem traceUTTppmpmmmmmmmmmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTppmpmmmmmmmmmp) stepsUTTppmpmmmmmmmmmp = some tableUTTppmpmmmmmmmmmp := by decide +kernel

def pathUTTppmpmmmmmmmmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) false,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true]

def stepsUTTppmpmmmmmmmmp : List Step :=
  [.capacity ⟨(0,1,4),[6],7,Bracket.fact (4,0,7) true⟩ false (628/907),
   .capacity ⟨(0,2,3),[5],7,Bracket.fact (3,0,7) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,2,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableUTTppmpmmmmmmmmp : List SFact := conclusions (initial 0 ++ pathUTTppmpmmmmmmmmp) stepsUTTppmpmmmmmmmmp

theorem traceUTTppmpmmmmmmmmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTppmpmmmmmmmmp) stepsUTTppmpmmmmmmmmp = some tableUTTppmpmmmmmmmmp := by decide +kernel

def pathUTTppmpmmmmmmmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) false,Bracket.fact (0,3,5) true]

def stepsUTTppmpmmmmmmmp : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,2,7,9⟩ (Bracket.fact (8,7,9) false),
   .mesh (0,1,3,7,6,5) true,
   .mesh (0,3,1,7,5,6) false,
   .mesh (1,0,3,5,6,7) false,
   .mesh (1,3,0,5,7,6) true,
   .mesh (3,0,1,6,5,7) true,
   .mesh (3,1,0,6,7,5) false]

def tableUTTppmpmmmmmmmp : List SFact := conclusions (initial 0 ++ pathUTTppmpmmmmmmmp) stepsUTTppmpmmmmmmmp

theorem traceUTTppmpmmmmmmmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTppmpmmmmmmmp) stepsUTTppmpmmmmmmmp = some tableUTTppmpmmmmmmmp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop
