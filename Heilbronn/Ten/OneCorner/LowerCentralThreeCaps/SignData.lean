module

public import Heilbronn.Ten.OneCorner.LowerCentralThreeCaps.SignReplay
public import Heilbronn.Ten.OneCorner.Pentagon.CaseTypes

/-! The 37 sign splits and 1,053 exact geometric deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.LowerCentralThreeCaps

open Cover SignTrace
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pathRTLmmmmm : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false]

def stepsRTLmmmmm : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,4,5) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,1,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true),
   .capacity ⟨(0,1,9),[5],6,Bracket.fact (9,0,6) true⟩ false (12101283/19625000),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,5,9) false)]

def tableRTLmmmmm : List SFact := conclusions (initial ++ pathRTLmmmmm) stepsRTLmmmmm

theorem traceRTLmmmmm_checked : replay (initial ++ pathRTLmmmmm) stepsRTLmmmmm = some tableRTLmmmmm := by decide +kernel

def pathRTLmmmmpm : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) false]

def stepsRTLmmmmpm : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,2,6⟩ (Bracket.fact (4,2,6) false),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,1,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,1,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨6,0,1,2,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,0,1,4,5⟩ (Bracket.fact (6,4,5) false),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,5,9) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,3,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmmpm : List SFact := conclusions (initial ++ pathRTLmmmmpm) stepsRTLmmmmpm

theorem traceRTLmmmmpm_checked : replay (initial ++ pathRTLmmmmpm) stepsRTLmmmmpm = some tableRTLmmmmpm := by decide +kernel

def pathRTLmmmmppmmm : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) true,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (5,6,9) false]

def stepsRTLmmmmppmmm : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,1,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,0,6) false),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,1,4,6,9⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,3,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,1,2,4,5⟩ (Bracket.fact (6,2,4) true),
   .plucker ⟨6,2,3,4,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmmppmmm : List SFact := conclusions (initial ++ pathRTLmmmmppmmm) stepsRTLmmmmppmmm

theorem traceRTLmmmmppmmm_checked : replay (initial ++ pathRTLmmmmppmmm) stepsRTLmmmmppmmm = some tableRTLmmmmppmmm := by decide +kernel

def pathRTLmmmmppmmpmm : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) true,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (5,6,9) true,Bracket.fact (0,4,5) false,Bracket.fact (0,4,6) false]

def stepsRTLmmmmppmmpmm : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmmppmmpmm : List SFact := conclusions (initial ++ pathRTLmmmmppmmpmm) stepsRTLmmmmppmmpmm

theorem traceRTLmmmmppmmpmm_checked : replay (initial ++ pathRTLmmmmppmmpmm) stepsRTLmmmmppmmpmm = some tableRTLmmmmppmmpmm := by decide +kernel

def pathRTLmmmmppmmpmp : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) true,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (5,6,9) true,Bracket.fact (0,4,5) false,Bracket.fact (0,4,6) true]

def stepsRTLmmmmppmmpmp : List Step :=
  [.plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,2,6⟩ (Bracket.fact (4,2,6) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,1,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,1,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmmppmmpmp : List SFact := conclusions (initial ++ pathRTLmmmmppmmpmp) stepsRTLmmmmppmmpmp

theorem traceRTLmmmmppmmpmp_checked : replay (initial ++ pathRTLmmmmppmmpmp) stepsRTLmmmmppmmpmp = some tableRTLmmmmppmmpmp := by decide +kernel

def pathRTLmmmmppmmppm : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) true,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (5,6,9) true,Bracket.fact (0,4,5) true,Bracket.fact (0,4,6) false]

def stepsRTLmmmmppmmppm : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmmppmmppm : List SFact := conclusions (initial ++ pathRTLmmmmppmmppm) stepsRTLmmmmppmmppm

theorem traceRTLmmmmppmmppm_checked : replay (initial ++ pathRTLmmmmppmmppm) stepsRTLmmmmppmmppm = some tableRTLmmmmppmmppm := by decide +kernel

def pathRTLmmmmppmmppp : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) true,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (5,6,9) true,Bracket.fact (0,4,5) true,Bracket.fact (0,4,6) true]

def stepsRTLmmmmppmmppp : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,2,6⟩ (Bracket.fact (4,2,6) false),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,1,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,1,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmmppmmppp : List SFact := conclusions (initial ++ pathRTLmmmmppmmppp) stepsRTLmmmmppmmppp

theorem traceRTLmmmmppmmppp_checked : replay (initial ++ pathRTLmmmmppmmppp) stepsRTLmmmmppmmppp = some tableRTLmmmmppmmppp := by decide +kernel

def pathRTLmmmmppmp : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) true,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) true]

def stepsRTLmmmmppmp : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,1,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,1,4,6,8⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmmppmp : List SFact := conclusions (initial ++ pathRTLmmmmppmp) stepsRTLmmmmppmp

theorem traceRTLmmmmppmp_checked : replay (initial ++ pathRTLmmmmppmp) stepsRTLmmmmppmp = some tableRTLmmmmppmp := by decide +kernel

def pathRTLmmmmppp : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) true,Bracket.fact (5,6,7) true]

def stepsRTLmmmmppp : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,1,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,3,6) false),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,6,8) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,3,5⟩ (Bracket.fact (6,1,3) false),
   .plucker ⟨6,0,1,3,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,1,3,9⟩ (Bracket.fact (6,3,9) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,1,3,4,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmmppp : List SFact := conclusions (initial ++ pathRTLmmmmppp) stepsRTLmmmmppp

theorem traceRTLmmmmppp_checked : replay (initial ++ pathRTLmmmmppp) stepsRTLmmmmppp = some tableRTLmmmmppp := by decide +kernel

def pathRTLmmmpm : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) true,Bracket.fact (0,5,9) false]

def stepsRTLmmmpm : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,4,5) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,2,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,2,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmpm : List SFact := conclusions (initial ++ pathRTLmmmpm) stepsRTLmmmpm

theorem traceRTLmmmpm_checked : replay (initial ++ pathRTLmmmpm) stepsRTLmmmpm = some tableRTLmmmpm := by decide +kernel

def pathRTLmmmppmmm : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) true,Bracket.fact (0,5,9) true,Bracket.fact (5,6,7) false,Bracket.fact (0,3,6) false,Bracket.fact (0,4,5) false]

def stepsRTLmmmppmmm : List Step :=
  [.plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,2,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,2,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,2,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,6,8) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmppmmm : List SFact := conclusions (initial ++ pathRTLmmmppmmm) stepsRTLmmmppmmm

theorem traceRTLmmmppmmm_checked : replay (initial ++ pathRTLmmmppmmm) stepsRTLmmmppmmm = some tableRTLmmmppmmm := by decide +kernel

def pathRTLmmmppmmp : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) true,Bracket.fact (0,5,9) true,Bracket.fact (5,6,7) false,Bracket.fact (0,3,6) false,Bracket.fact (0,4,5) true]

def stepsRTLmmmppmmp : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,2,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,2,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,2,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,6,8) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmppmmp : List SFact := conclusions (initial ++ pathRTLmmmppmmp) stepsRTLmmmppmmp

theorem traceRTLmmmppmmp_checked : replay (initial ++ pathRTLmmmppmmp) stepsRTLmmmppmmp = some tableRTLmmmppmmp := by decide +kernel

def pathRTLmmmppmpmmmmm : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) true,Bracket.fact (0,5,9) true,Bracket.fact (5,6,7) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,5) false,Bracket.fact (1,3,6) false,Bracket.fact (1,6,7) false,Bracket.fact (2,4,6) false,Bracket.fact (2,6,8) false]

def stepsRTLmmmppmpmmmmm : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨1,0,3,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,6,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmppmpmmmmm : List SFact := conclusions (initial ++ pathRTLmmmppmpmmmmm) stepsRTLmmmppmpmmmmm

theorem traceRTLmmmppmpmmmmm_checked : replay (initial ++ pathRTLmmmppmpmmmmm) stepsRTLmmmppmpmmmmm = some tableRTLmmmppmpmmmmm := by decide +kernel

def pathRTLmmmppmpmmmmp : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) true,Bracket.fact (0,5,9) true,Bracket.fact (5,6,7) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,5) false,Bracket.fact (1,3,6) false,Bracket.fact (1,6,7) false,Bracket.fact (2,4,6) false,Bracket.fact (2,6,8) true]

def stepsRTLmmmppmpmmmmp : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨1,0,3,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,6,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmppmpmmmmp : List SFact := conclusions (initial ++ pathRTLmmmppmpmmmmp) stepsRTLmmmppmpmmmmp

theorem traceRTLmmmppmpmmmmp_checked : replay (initial ++ pathRTLmmmppmpmmmmp) stepsRTLmmmppmpmmmmp = some tableRTLmmmppmpmmmmp := by decide +kernel

def pathRTLmmmppmpmmmp : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) true,Bracket.fact (0,5,9) true,Bracket.fact (5,6,7) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,5) false,Bracket.fact (1,3,6) false,Bracket.fact (1,6,7) false,Bracket.fact (2,4,6) true]

def stepsRTLmmmppmpmmmp : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨1,0,3,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,2,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmppmpmmmp : List SFact := conclusions (initial ++ pathRTLmmmppmpmmmp) stepsRTLmmmppmpmmmp

theorem traceRTLmmmppmpmmmp_checked : replay (initial ++ pathRTLmmmppmpmmmp) stepsRTLmmmppmpmmmp = some tableRTLmmmppmpmmmp := by decide +kernel

def pathRTLmmmppmpmmp : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) true,Bracket.fact (0,5,9) true,Bracket.fact (5,6,7) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,5) false,Bracket.fact (1,3,6) false,Bracket.fact (1,6,7) true]

def stepsRTLmmmppmpmmp : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨1,0,3,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmppmpmmp : List SFact := conclusions (initial ++ pathRTLmmmppmpmmp) stepsRTLmmmppmpmmp

theorem traceRTLmmmppmpmmp_checked : replay (initial ++ pathRTLmmmppmpmmp) stepsRTLmmmppmpmmp = some tableRTLmmmppmpmmp := by decide +kernel

def pathRTLmmmppmpmp : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) true,Bracket.fact (0,5,9) true,Bracket.fact (5,6,7) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,5) false,Bracket.fact (1,3,6) true]

def stepsRTLmmmppmpmp : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨6,0,1,3,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmppmpmp : List SFact := conclusions (initial ++ pathRTLmmmppmpmp) stepsRTLmmmppmpmp

theorem traceRTLmmmppmpmp_checked : replay (initial ++ pathRTLmmmppmpmp) stepsRTLmmmppmpmp = some tableRTLmmmppmpmp := by decide +kernel

def pathRTLmmmppmppmmm : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) true,Bracket.fact (0,5,9) true,Bracket.fact (5,6,7) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,5) true,Bracket.fact (1,3,6) false,Bracket.fact (1,6,7) false,Bracket.fact (2,4,6) false]

def stepsRTLmmmppmppmmm : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨1,0,3,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,6,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmppmppmmm : List SFact := conclusions (initial ++ pathRTLmmmppmppmmm) stepsRTLmmmppmppmmm

theorem traceRTLmmmppmppmmm_checked : replay (initial ++ pathRTLmmmppmppmmm) stepsRTLmmmppmppmmm = some tableRTLmmmppmppmmm := by decide +kernel

def pathRTLmmmppmppmmp : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) true,Bracket.fact (0,5,9) true,Bracket.fact (5,6,7) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,5) true,Bracket.fact (1,3,6) false,Bracket.fact (1,6,7) false,Bracket.fact (2,4,6) true]

def stepsRTLmmmppmppmmp : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨1,0,3,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,2,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmppmppmmp : List SFact := conclusions (initial ++ pathRTLmmmppmppmmp) stepsRTLmmmppmppmmp

theorem traceRTLmmmppmppmmp_checked : replay (initial ++ pathRTLmmmppmppmmp) stepsRTLmmmppmppmmp = some tableRTLmmmppmppmmp := by decide +kernel

def pathRTLmmmppmppmp : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) true,Bracket.fact (0,5,9) true,Bracket.fact (5,6,7) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,5) true,Bracket.fact (1,3,6) false,Bracket.fact (1,6,7) true]

def stepsRTLmmmppmppmp : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨1,0,3,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmppmppmp : List SFact := conclusions (initial ++ pathRTLmmmppmppmp) stepsRTLmmmppmppmp

theorem traceRTLmmmppmppmp_checked : replay (initial ++ pathRTLmmmppmppmp) stepsRTLmmmppmppmp = some tableRTLmmmppmppmp := by decide +kernel

def pathRTLmmmppmppp : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) true,Bracket.fact (0,5,9) true,Bracket.fact (5,6,7) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,5) true,Bracket.fact (1,3,6) true]

def stepsRTLmmmppmppp : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨6,0,1,3,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmppmppp : List SFact := conclusions (initial ++ pathRTLmmmppmppp) stepsRTLmmmppmppp

theorem traceRTLmmmppmppp_checked : replay (initial ++ pathRTLmmmppmppp) stepsRTLmmmppmppp = some tableRTLmmmppmppp := by decide +kernel

def pathRTLmmmppp : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) true,Bracket.fact (0,5,9) true,Bracket.fact (5,6,7) true]

def stepsRTLmmmppp : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,2,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,2,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,3,6) false),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,6,8) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,4,5,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,1,2,3,5⟩ (Bracket.fact (6,1,3) false),
   .plucker ⟨6,1,3,4,9⟩ (Bracket.fact (6,3,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmmppp : List SFact := conclusions (initial ++ pathRTLmmmppp) stepsRTLmmmppp

theorem traceRTLmmmppp_checked : replay (initial ++ pathRTLmmmppp) stepsRTLmmmppp = some tableRTLmmmppp := by decide +kernel

def pathRTLmmpmm : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false]

def stepsRTLmmpmm : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,2,6⟩ (Bracket.fact (4,2,6) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,1,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,1,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,1,2,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,5,9) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,3,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmpmm : List SFact := conclusions (initial ++ pathRTLmmpmm) stepsRTLmmpmm

theorem traceRTLmmpmm_checked : replay (initial ++ pathRTLmmpmm) stepsRTLmmpmm = some tableRTLmmpmm := by decide +kernel

def pathRTLmmpmpm : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (5,6,9) false]

def stepsRTLmmpmpm : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,1,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,6,9⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,3,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,1,2,4,5⟩ (Bracket.fact (6,2,4) true),
   .plucker ⟨6,2,3,4,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmpmpm : List SFact := conclusions (initial ++ pathRTLmmpmpm) stepsRTLmmpmpm

theorem traceRTLmmpmpm_checked : replay (initial ++ pathRTLmmpmpm) stepsRTLmmpmpm = some tableRTLmmpmpm := by decide +kernel

def pathRTLmmpmppm : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (5,6,9) true,Bracket.fact (0,3,5) false]

def stepsRTLmmpmppm : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,2,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,1,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,5,8) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmpmppm : List SFact := conclusions (initial ++ pathRTLmmpmppm) stepsRTLmmpmppm

theorem traceRTLmmpmppm_checked : replay (initial ++ pathRTLmmpmppm) stepsRTLmmpmppm = some tableRTLmmpmppm := by decide +kernel

def pathRTLmmpmpppmmm : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (5,6,9) true,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) false,Bracket.fact (1,3,6) false,Bracket.fact (1,6,7) false]

def stepsRTLmmpmpppmmm : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨1,0,3,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,2,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,5,8) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmpmpppmmm : List SFact := conclusions (initial ++ pathRTLmmpmpppmmm) stepsRTLmmpmpppmmm

theorem traceRTLmmpmpppmmm_checked : replay (initial ++ pathRTLmmpmpppmmm) stepsRTLmmpmpppmmm = some tableRTLmmpmpppmmm := by decide +kernel

def pathRTLmmpmpppmmp : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (5,6,9) true,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) false,Bracket.fact (1,3,6) false,Bracket.fact (1,6,7) true]

def stepsRTLmmpmpppmmp : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨1,0,3,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,2,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,5,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmpmpppmmp : List SFact := conclusions (initial ++ pathRTLmmpmpppmmp) stepsRTLmmpmpppmmp

theorem traceRTLmmpmpppmmp_checked : replay (initial ++ pathRTLmmpmpppmmp) stepsRTLmmpmpppmmp = some tableRTLmmpmpppmmp := by decide +kernel

def pathRTLmmpmpppmpm : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (5,6,9) true,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) false,Bracket.fact (1,3,6) true,Bracket.fact (1,6,8) false]

def stepsRTLmmpmpppmpm : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,5,8) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmpmpppmpm : List SFact := conclusions (initial ++ pathRTLmmpmpppmpm) stepsRTLmmpmpppmpm

theorem traceRTLmmpmpppmpm_checked : replay (initial ++ pathRTLmmpmpppmpm) stepsRTLmmpmpppmpm = some tableRTLmmpmpppmpm := by decide +kernel

def pathRTLmmpmpppmppm : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (5,6,9) true,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) false,Bracket.fact (1,3,6) true,Bracket.fact (1,6,8) true,Bracket.fact (2,4,6) false]

def stepsRTLmmpmpppmppm : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,6,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,2,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,5,8) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmpmpppmppm : List SFact := conclusions (initial ++ pathRTLmmpmpppmppm) stepsRTLmmpmpppmppm

theorem traceRTLmmpmpppmppm_checked : replay (initial ++ pathRTLmmpmpppmppm) stepsRTLmmpmpppmppm = some tableRTLmmpmpppmppm := by decide +kernel

def pathRTLmmpmpppmppp : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (5,6,9) true,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) false,Bracket.fact (1,3,6) true,Bracket.fact (1,6,8) true,Bracket.fact (2,4,6) true]

def stepsRTLmmpmpppmppp : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,2,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,5,8) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmpmpppmppp : List SFact := conclusions (initial ++ pathRTLmmpmpppmppp) stepsRTLmmpmpppmppp

theorem traceRTLmmpmpppmppp_checked : replay (initial ++ pathRTLmmpmpppmppp) stepsRTLmmpmpppmppp = some tableRTLmmpmpppmppp := by decide +kernel

def pathRTLmmpmpppp : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (5,6,9) true,Bracket.fact (0,3,5) true,Bracket.fact (0,4,6) true]

def stepsRTLmmpmpppp : List Step :=
  [.plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,1,2,6⟩ (Bracket.fact (4,2,6) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,1,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,1,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmpmpppp : List SFact := conclusions (initial ++ pathRTLmmpmpppp) stepsRTLmmpmpppp

theorem traceRTLmmpmpppp_checked : replay (initial ++ pathRTLmmpmpppp) stepsRTLmmpmpppp = some tableRTLmmpmpppp := by decide +kernel

def pathRTLmmppmm : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) true,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false]

def stepsRTLmmppmm : List Step :=
  [.plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,2,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,2,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,0,6) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmppmm : List SFact := conclusions (initial ++ pathRTLmmppmm) stepsRTLmmppmm

theorem traceRTLmmppmm_checked : replay (initial ++ pathRTLmmppmm) stepsRTLmmppmm = some tableRTLmmppmm := by decide +kernel

def pathRTLmmppmpm : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) true,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) true,Bracket.fact (0,3,5) false]

def stepsRTLmmppmpm : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,2,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,2,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,1,4,6,8⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,4,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmppmpm : List SFact := conclusions (initial ++ pathRTLmmppmpm) stepsRTLmmppmpm

theorem traceRTLmmppmpm_checked : replay (initial ++ pathRTLmmppmpm) stepsRTLmmppmpm = some tableRTLmmppmpm := by decide +kernel

def pathRTLmmppmppm : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) true,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) true,Bracket.fact (0,3,5) true,Bracket.fact (0,3,6) false]

def stepsRTLmmppmppm : List Step :=
  [.plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,2,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,2,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,2,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmppmppm : List SFact := conclusions (initial ++ pathRTLmmppmppm) stepsRTLmmppmppm

theorem traceRTLmmppmppm_checked : replay (initial ++ pathRTLmmppmppm) stepsRTLmmppmppm = some tableRTLmmppmppm := by decide +kernel

def pathRTLmmppmppp : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) true,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) true,Bracket.fact (0,3,5) true,Bracket.fact (0,3,6) true]

def stepsRTLmmppmppp : List Step :=
  [.plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,1,4,6,8⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,4,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmppmppp : List SFact := conclusions (initial ++ pathRTLmmppmppp) stepsRTLmmppmppp

theorem traceRTLmmppmppp_checked : replay (initial ++ pathRTLmmppmppp) stepsRTLmmppmppp = some tableRTLmmppmppp := by decide +kernel

def pathRTLmmppp : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) true,Bracket.fact (5,6,7) true]

def stepsRTLmmppp : List Step :=
  [.plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,2,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,2,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,3,6) false),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,4,5,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,1,2,3,5⟩ (Bracket.fact (6,1,3) false),
   .plucker ⟨6,1,3,4,9⟩ (Bracket.fact (6,3,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmmppp : List SFact := conclusions (initial ++ pathRTLmmppp) stepsRTLmmppp

theorem traceRTLmmppp_checked : replay (initial ++ pathRTLmmppp) stepsRTLmmppp = some tableRTLmmppp := by decide +kernel

def pathRTLmp : List SFact := [Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) true]

def stepsRTLmp : List Step :=
  [.plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,6) false),
   .plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,6,8) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,2,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,0,2,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,2,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,1,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,3,5⟩ (Bracket.fact (6,3,5) true),
   .plucker ⟨6,0,1,4,5⟩ (Bracket.fact (6,4,5) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,5,9) false),
   .plucker ⟨6,0,3,4,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRTLmp : List SFact := conclusions (initial ++ pathRTLmp) stepsRTLmp

theorem traceRTLmp_checked : replay (initial ++ pathRTLmp) stepsRTLmp = some tableRTLmp := by decide +kernel

def pathRTLp : List SFact := [Bracket.fact (0,5,7) true]

def stepsRTLp : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) false),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,4,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,2,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,2,4,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,3,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,1,3,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true),
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (7,0,6) false⟩ true (12101283/19625000),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨6,0,2,5,7⟩ (Bracket.fact (6,5,7) true)]

def tableRTLp : List SFact := conclusions (initial ++ pathRTLp) stepsRTLp

theorem traceRTLp_checked : replay (initial ++ pathRTLp) stepsRTLp = some tableRTLp := by decide +kernel

def path : ℕ → List SFact
  | 0 => pathRTLmmmmm
  | 1 => pathRTLmmmmpm
  | 2 => pathRTLmmmmppmmm
  | 3 => pathRTLmmmmppmmpmm
  | 4 => pathRTLmmmmppmmpmp
  | 5 => pathRTLmmmmppmmppm
  | 6 => pathRTLmmmmppmmppp
  | 7 => pathRTLmmmmppmp
  | 8 => pathRTLmmmmppp
  | 9 => pathRTLmmmpm
  | 10 => pathRTLmmmppmmm
  | 11 => pathRTLmmmppmmp
  | 12 => pathRTLmmmppmpmmmmm
  | 13 => pathRTLmmmppmpmmmmp
  | 14 => pathRTLmmmppmpmmmp
  | 15 => pathRTLmmmppmpmmp
  | 16 => pathRTLmmmppmpmp
  | 17 => pathRTLmmmppmppmmm
  | 18 => pathRTLmmmppmppmmp
  | 19 => pathRTLmmmppmppmp
  | 20 => pathRTLmmmppmppp
  | 21 => pathRTLmmmppp
  | 22 => pathRTLmmpmm
  | 23 => pathRTLmmpmpm
  | 24 => pathRTLmmpmppm
  | 25 => pathRTLmmpmpppmmm
  | 26 => pathRTLmmpmpppmmp
  | 27 => pathRTLmmpmpppmpm
  | 28 => pathRTLmmpmpppmppm
  | 29 => pathRTLmmpmpppmppp
  | 30 => pathRTLmmpmpppp
  | 31 => pathRTLmmppmm
  | 32 => pathRTLmmppmpm
  | 33 => pathRTLmmppmppm
  | 34 => pathRTLmmppmppp
  | 35 => pathRTLmmppp
  | 36 => pathRTLmp
  | 37 => pathRTLp
  | _ => []

def tree : Cover.Tree Pentagon.Split :=
  .node ⟨(0,5,7),by decide⟩ [
    .node ⟨(0,6,7),by decide⟩ [
      .node ⟨(0,5,8),by decide⟩ [
        .node ⟨(0,6,8),by decide⟩ [
          .node ⟨(0,5,9),by decide⟩ [
            .closed 0,
            .node ⟨(0,6,9),by decide⟩ [
              .closed 1,
              .node ⟨(5,6,7),by decide⟩ [
                .node ⟨(5,6,8),by decide⟩ [
                  .node ⟨(5,6,9),by decide⟩ [
                    .closed 2,
                    .node ⟨(0,4,5),by decide⟩ [
                      .node ⟨(0,4,6),by decide⟩ [
                        .closed 3,
                        .closed 4],
                      .node ⟨(0,4,6),by decide⟩ [
                        .closed 5,
                        .closed 6]]],
                  .closed 7],
                .closed 8]]],
          .node ⟨(0,5,9),by decide⟩ [
            .closed 9,
            .node ⟨(5,6,7),by decide⟩ [
              .node ⟨(0,3,6),by decide⟩ [
                .node ⟨(0,4,5),by decide⟩ [
                  .closed 10,
                  .closed 11],
                .node ⟨(0,4,5),by decide⟩ [
                  .node ⟨(1,3,6),by decide⟩ [
                    .node ⟨(1,6,7),by decide⟩ [
                      .node ⟨(2,4,6),by decide⟩ [
                        .node ⟨(2,6,8),by decide⟩ [
                          .closed 12,
                          .closed 13],
                        .closed 14],
                      .closed 15],
                    .closed 16],
                  .node ⟨(1,3,6),by decide⟩ [
                    .node ⟨(1,6,7),by decide⟩ [
                      .node ⟨(2,4,6),by decide⟩ [
                        .closed 17,
                        .closed 18],
                      .closed 19],
                    .closed 20]]],
              .closed 21]]],
        .node ⟨(0,6,8),by decide⟩ [
          .node ⟨(0,6,9),by decide⟩ [
            .closed 22,
            .node ⟨(5,6,9),by decide⟩ [
              .closed 23,
              .node ⟨(0,3,5),by decide⟩ [
                .closed 24,
                .node ⟨(0,4,6),by decide⟩ [
                  .node ⟨(1,3,6),by decide⟩ [
                    .node ⟨(1,6,7),by decide⟩ [
                      .closed 25,
                      .closed 26],
                    .node ⟨(1,6,8),by decide⟩ [
                      .closed 27,
                      .node ⟨(2,4,6),by decide⟩ [
                        .closed 28,
                        .closed 29]]],
                  .closed 30]]]],
          .node ⟨(5,6,7),by decide⟩ [
            .node ⟨(5,6,8),by decide⟩ [
              .closed 31,
              .node ⟨(0,3,5),by decide⟩ [
                .closed 32,
                .node ⟨(0,3,6),by decide⟩ [
                  .closed 33,
                  .closed 34]]],
            .closed 35]]],
      .closed 36],
    .closed 37]

end Heilbronn.Ten.OneCorner.LowerCentralThreeCaps
