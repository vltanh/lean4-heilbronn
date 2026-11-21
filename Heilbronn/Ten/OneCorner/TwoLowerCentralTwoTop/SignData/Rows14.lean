module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathUTTpmppmmmmmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false,Bracket.fact (1,8,9) true]

def stepsUTTpmppmmmmmp : List Step :=
  [.plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,2,4,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,2,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableUTTpmppmmmmmp : List SFact := conclusions (initial 0 ++ pathUTTpmppmmmmmp) stepsUTTpmppmmmmmp

theorem traceUTTpmppmmmmmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTpmppmmmmmp) stepsUTTpmppmmmmmp = some tableUTTpmppmmmmmp := by decide +kernel

def pathUTTpmppmmmmpmmm : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) true,Bracket.fact (1,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (0,3,5) false]

def stepsUTTpmppmmmmpmmm : List Step :=
  [.capacity ⟨(0,2,3),[5],7,Bracket.fact (3,0,7) false⟩ true (628/907),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) false),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,2,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .capacity ⟨(2,3,6),[5],7,Bracket.fact (3,6,7) false⟩ true (150836797/226750000)]

def tableUTTpmppmmmmpmmm : List SFact := conclusions (initial 0 ++ pathUTTpmppmmmmpmmm) stepsUTTpmppmmmmpmmm

theorem traceUTTpmppmmmmpmmm_checked : replay (boundsList 0) (initial 0 ++ pathUTTpmppmmmmpmmm) stepsUTTpmppmmmmpmmm = some tableUTTpmppmmmmpmmm := by decide +kernel

def pathUTTpmppmmmmpmmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) true,Bracket.fact (1,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (0,3,5) true]

def stepsUTTpmppmmmmpmmp : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) false),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,8,9) true),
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
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,2,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .mesh (0,1,3,7,6,5) true,
   .mesh (0,3,1,7,5,6) false,
   .mesh (1,0,3,5,6,7) false,
   .mesh (1,3,0,5,7,6) true,
   .mesh (3,0,1,6,5,7) true,
   .mesh (3,1,0,6,7,5) false]

def tableUTTpmppmmmmpmmp : List SFact := conclusions (initial 0 ++ pathUTTpmppmmmmpmmp) stepsUTTpmppmmmmpmmp

theorem traceUTTpmppmmmmpmmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTpmppmmmmpmmp) stepsUTTpmppmmmmpmmp = some tableUTTpmppmmmmpmmp := by decide +kernel

def pathUTTpmppmmmmpmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) true,Bracket.fact (1,8,9) false,Bracket.fact (1,3,7) true]

def stepsUTTpmppmmmmpmp : List Step :=
  [.plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) false),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,2,7⟩ (Bracket.fact (3,0,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨3,1,2,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,3,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,2,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false)]

def tableUTTpmppmmmmpmp : List SFact := conclusions (initial 0 ++ pathUTTpmppmmmmpmp) stepsUTTpmppmmmmpmp

theorem traceUTTpmppmmmmpmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTpmppmmmmpmp) stepsUTTpmppmmmmpmp = some tableUTTpmppmmmmpmp := by decide +kernel

def pathUTTpmppmmmmpp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) true,Bracket.fact (1,8,9) true]

def stepsUTTpmppmmmmpp : List Step :=
  [.plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) false),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,2,4,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,2,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false)]

def tableUTTpmppmmmmpp : List SFact := conclusions (initial 0 ++ pathUTTpmppmmmmpp) stepsUTTpmppmmmmpp

theorem traceUTTpmppmmmmpp_checked : replay (boundsList 0) (initial 0 ++ pathUTTpmppmmmmpp) stepsUTTpmppmmmmpp = some tableUTTpmppmmmmpp := by decide +kernel

def pathUTTpmppmmmp : List SFact := [Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (2,7,8) true]

def stepsUTTpmppmmmp : List Step :=
  [.plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) false),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,2,4,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) false),
   .interpolate ⟨9,(0,4,8),2,7,true⟩,
   .interpolate ⟨5,(0,1,2),7,9,true⟩]

def tableUTTpmppmmmp : List SFact := conclusions (initial 0 ++ pathUTTpmppmmmp) stepsUTTpmppmmmp

theorem traceUTTpmppmmmp_checked : replay (boundsList 0) (initial 0 ++ pathUTTpmppmmmp) stepsUTTpmppmmmp = some tableUTTpmppmmmp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop
