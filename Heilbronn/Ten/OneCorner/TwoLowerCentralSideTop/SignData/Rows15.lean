module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathRTUpmpmmppmmm : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (1,8,9) false,Bracket.fact (1,3,9) false,Bracket.fact (5,6,7) false]

def stepsRTUpmpmmppmmm : List Step :=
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
   .plucker ⟨4,0,1,7,9⟩ (Bracket.fact (4,0,9) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,2,9) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨4,0,5,7,9⟩ (Bracket.fact (4,5,9) true),
   .plucker ⟨4,1,2,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) false),
   .plucker ⟨9,0,1,3,5⟩ (Bracket.fact (9,3,5) false)]

def tableRTUpmpmmppmmm : List SFact := conclusions (initial 2 ++ pathRTUpmpmmppmmm) stepsRTUpmpmmppmmm

theorem traceRTUpmpmmppmmm_checked : replay (boundsList 2) (initial 2 ++ pathRTUpmpmmppmmm) stepsRTUpmpmmppmmm = some tableRTUpmpmmppmmm := by decide +kernel

def pathRTUpmpmmppmmpm : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (1,8,9) false,Bracket.fact (1,3,9) false,Bracket.fact (5,6,7) true,Bracket.fact (0,3,5) false]

def stepsRTUpmpmmppmmpm : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,8,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,7,9⟩ (Bracket.fact (4,0,9) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,2,9) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨4,0,5,7,9⟩ (Bracket.fact (4,5,9) true),
   .plucker ⟨4,1,2,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,5,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableRTUpmpmmppmmpm : List SFact := conclusions (initial 2 ++ pathRTUpmpmmppmmpm) stepsRTUpmpmmppmmpm

theorem traceRTUpmpmmppmmpm_checked : replay (boundsList 2) (initial 2 ++ pathRTUpmpmmppmmpm) stepsRTUpmpmmppmmpm = some tableRTUpmpmmppmmpm := by decide +kernel

def pathRTUpmpmmppmmpp : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (1,8,9) false,Bracket.fact (1,3,9) false,Bracket.fact (5,6,7) true,Bracket.fact (0,3,5) true]

def stepsRTUpmpmmppmmpp : List Step :=
  [.plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,3,8,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,7,9⟩ (Bracket.fact (4,0,9) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,2,9) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨4,0,5,7,9⟩ (Bracket.fact (4,5,9) true),
   .plucker ⟨4,1,2,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨5,0,1,3,9⟩ (Bracket.fact (5,3,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,5,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) false),
   .mesh (0,1,3,9,6,5) true,
   .mesh (0,3,1,9,5,6) false,
   .mesh (1,0,3,5,6,9) false,
   .mesh (1,3,0,5,9,6) true,
   .mesh (3,0,1,6,5,9) true,
   .mesh (3,1,0,6,9,5) false]

def tableRTUpmpmmppmmpp : List SFact := conclusions (initial 2 ++ pathRTUpmpmmppmmpp) stepsRTUpmpmmppmmpp

theorem traceRTUpmpmmppmmpp_checked : replay (boundsList 2) (initial 2 ++ pathRTUpmpmmppmmpp) stepsRTUpmpmmppmmpp = some tableRTUpmpmmppmmpp := by decide +kernel

def pathRTUpmpmmppmp : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (1,8,9) false,Bracket.fact (1,3,9) true]

def stepsRTUpmpmmppmp : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,8,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,1,2,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨4,0,1,7,9⟩ (Bracket.fact (4,0,9) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,2,9) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨4,0,5,7,9⟩ (Bracket.fact (4,5,9) true),
   .plucker ⟨4,1,2,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableRTUpmpmmppmp : List SFact := conclusions (initial 2 ++ pathRTUpmpmmppmp) stepsRTUpmpmmppmp

theorem traceRTUpmpmmppmp_checked : replay (boundsList 2) (initial 2 ++ pathRTUpmpmmppmp) stepsRTUpmpmmppmp = some tableRTUpmpmmppmp := by decide +kernel

def pathRTUpmpmmppp : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,9) true,Bracket.fact (4,7,9) true,Bracket.fact (1,8,9) true]

def stepsRTUpmpmmppp : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,8,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,3,9) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,1,2,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨4,0,1,7,9⟩ (Bracket.fact (4,0,9) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,2,9) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨4,0,5,7,9⟩ (Bracket.fact (4,5,9) true),
   .plucker ⟨4,1,2,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) false)]

def tableRTUpmpmmppp : List SFact := conclusions (initial 2 ++ pathRTUpmpmmppp) stepsRTUpmpmmppp

theorem traceRTUpmpmmppp_checked : replay (boundsList 2) (initial 2 ++ pathRTUpmpmmppp) stepsRTUpmpmmppp = some tableRTUpmpmmppp := by decide +kernel

def pathRTUpmpmpm : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,9) false]

def stepsRTUpmpmpm : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,3,9) false),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,1,3,9⟩ (Bracket.fact (6,3,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,4,9) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨9,0,1,3,5⟩ (Bracket.fact (9,3,5) false)]

def tableRTUpmpmpm : List SFact := conclusions (initial 2 ++ pathRTUpmpmpm) stepsRTUpmpmpm

theorem traceRTUpmpmpm_checked : replay (boundsList 2) (initial 2 ++ pathRTUpmpmpm) stepsRTUpmpmpm = some tableRTUpmpmpm := by decide +kernel

def pathRTUpmpmppm : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,9) true,Bracket.fact (4,7,9) false]

def stepsRTUpmpmppm : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,9) true),
   .plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,1,3,9⟩ (Bracket.fact (6,3,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .plucker ⟨9,0,2,3,5⟩ (Bracket.fact (9,3,5) false)]

def tableRTUpmpmppm : List SFact := conclusions (initial 2 ++ pathRTUpmpmppm) stepsRTUpmpmppm

theorem traceRTUpmpmppm_checked : replay (boundsList 2) (initial 2 ++ pathRTUpmpmppm) stepsRTUpmpmppm = some tableRTUpmpmppm := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
