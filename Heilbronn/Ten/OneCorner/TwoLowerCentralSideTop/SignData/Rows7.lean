module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathRUTpmmpmm : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false]

def stepsRUTpmmpmm : List Step :=
  [.plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,3,8) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,1,2,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,1,2,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,4,8⟩ (Bracket.fact (5,4,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,4,8) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,4,6⟩ (Bracket.fact (8,4,6) true),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableRUTpmmpmm : List SFact := conclusions (initial 1 ++ pathRUTpmmpmm) stepsRUTpmmpmm

theorem traceRUTpmmpmm_checked : replay (boundsList 1) (initial 1 ++ pathRUTpmmpmm) stepsRUTpmmpmm = some tableRUTpmmpmm := by decide +kernel

def pathRUTpmmpmpm : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) true,Bracket.fact (4,7,8) false]

def stepsRUTpmmpmpm : List Step :=
  [.plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,2,4,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,4,8⟩ (Bracket.fact (5,4,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,4,6⟩ (Bracket.fact (8,4,6) true),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableRUTpmmpmpm : List SFact := conclusions (initial 1 ++ pathRUTpmmpmpm) stepsRUTpmmpmpm

theorem traceRUTpmmpmpm_checked : replay (boundsList 1) (initial 1 ++ pathRUTpmmpmpm) stepsRUTpmmpmpm = some tableRUTpmmpmpm := by decide +kernel

def pathRUTpmmpmppm : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) true,Bracket.fact (4,7,8) true,Bracket.fact (2,8,9) false]

def stepsRUTpmmpmppm : List Step :=
  [.plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,2,4,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,2,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,0,5,7,8⟩ (Bracket.fact (4,5,8) true),
   .plucker ⟨4,1,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,7,9⟩ (Bracket.fact (8,7,9) true)]

def tableRUTpmmpmppm : List SFact := conclusions (initial 1 ++ pathRUTpmmpmppm) stepsRUTpmmpmppm

theorem traceRUTpmmpmppm_checked : replay (boundsList 1) (initial 1 ++ pathRUTpmmpmppm) stepsRUTpmmpmppm = some tableRUTpmmpmppm := by decide +kernel

def pathRUTpmmpmpppmm : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) true,Bracket.fact (4,7,8) true,Bracket.fact (2,8,9) true,Bracket.fact (1,3,8) false,Bracket.fact (5,6,7) false]

def stepsRUTpmmpmpppmm : List Step :=
  [.plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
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
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .interpolate ⟨5,(2,6,7),6,8,false⟩]

def tableRUTpmmpmpppmm : List SFact := conclusions (initial 1 ++ pathRUTpmmpmpppmm) stepsRUTpmmpmpppmm

theorem traceRUTpmmpmpppmm_checked : replay (boundsList 1) (initial 1 ++ pathRUTpmmpmpppmm) stepsRUTpmmpmpppmm = some tableRUTpmmpmpppmm := by decide +kernel

def pathRUTpmmpmpppmpm : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) true,Bracket.fact (4,7,8) true,Bracket.fact (2,8,9) true,Bracket.fact (1,3,8) false,Bracket.fact (5,6,7) true,Bracket.fact (5,6,8) false]

def stepsRUTpmmpmpppmpm : List Step :=
  [.plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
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
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,6,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,5,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableRUTpmmpmpppmpm : List SFact := conclusions (initial 1 ++ pathRUTpmmpmpppmpm) stepsRUTpmmpmpppmpm

theorem traceRUTpmmpmpppmpm_checked : replay (boundsList 1) (initial 1 ++ pathRUTpmmpmpppmpm) stepsRUTpmmpmpppmpm = some tableRUTpmmpmpppmpm := by decide +kernel

def pathRUTpmmpmpppmpp : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) true,Bracket.fact (4,7,8) true,Bracket.fact (2,8,9) true,Bracket.fact (1,3,8) false,Bracket.fact (5,6,7) true,Bracket.fact (5,6,8) true]

def stepsRUTpmmpmpppmpp : List Step :=
  [.plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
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
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,5,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false)]

def tableRUTpmmpmpppmpp : List SFact := conclusions (initial 1 ++ pathRUTpmmpmpppmpp) stepsRUTpmmpmpppmpp

theorem traceRUTpmmpmpppmpp_checked : replay (boundsList 1) (initial 1 ++ pathRUTpmmpmpppmpp) stepsRUTpmmpmpppmpp = some tableRUTpmmpmpppmpp := by decide +kernel

def pathRUTpmmpmpppp : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) true,Bracket.fact (4,7,8) true,Bracket.fact (2,8,9) true,Bracket.fact (1,3,8) true]

def stepsRUTpmmpmpppp : List Step :=
  [.plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,4,8) false),
   .plucker ⟨3,0,1,2,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨3,1,2,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨4,0,2,5,8⟩ (Bracket.fact (4,5,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,1,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨5,0,1,3,8⟩ (Bracket.fact (5,0,3) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,1,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def tableRUTpmmpmpppp : List SFact := conclusions (initial 1 ++ pathRUTpmmpmpppp) stepsRUTpmmpmpppp

theorem traceRUTpmmpmpppp_checked : replay (boundsList 1) (initial 1 ++ pathRUTpmmpmpppp) stepsRUTpmmpmpppp = some tableRUTpmmpmpppp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
