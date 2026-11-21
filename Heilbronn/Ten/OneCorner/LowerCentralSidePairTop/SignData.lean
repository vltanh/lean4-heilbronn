module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePairTop.SignReplay
public import Heilbronn.Ten.OneCorner.Pentagon.CaseTypes

/-! The 34 sign splits and 908 geometric deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.LowerCentralSidePairTop

open Cover SignTrace
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pathRRTmmmmmmmmmmmmmmmmm : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (5,6,9) false,Bracket.fact (0,4,5) false,Bracket.fact (0,4,6) false,Bracket.fact (0,5,6) false,Bracket.fact (1,3,6) false,Bracket.fact (1,6,7) false,Bracket.fact (4,6,7) false]

def stepsRRTmmmmmmmmmmmmmmmmm : List Step :=
  [.capacity ⟨(0,2,4),[5],6,Bracket.fact (2,4,6) false⟩ true (157/250),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨1,0,3,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,6,8) false),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,0,6,7,8⟩ (Bracket.fact (4,6,8) false),
   .plucker ⟨5,0,3,6,9⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,2,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableRRTmmmmmmmmmmmmmmmmm : List SFact := conclusions (initial ++ pathRRTmmmmmmmmmmmmmmmmm) stepsRRTmmmmmmmmmmmmmmmmm

theorem traceRRTmmmmmmmmmmmmmmmmm_checked : replay (initial ++ pathRRTmmmmmmmmmmmmmmmmm) stepsRRTmmmmmmmmmmmmmmmmm = some tableRRTmmmmmmmmmmmmmmmmm := by decide +kernel

def pathRRTmmmmmmmmmmmmmmmmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (5,6,9) false,Bracket.fact (0,4,5) false,Bracket.fact (0,4,6) false,Bracket.fact (0,5,6) false,Bracket.fact (1,3,6) false,Bracket.fact (1,6,7) false,Bracket.fact (4,6,7) true]

def stepsRRTmmmmmmmmmmmmmmmmp : List Step :=
  [.capacity ⟨(0,2,4),[5],6,Bracket.fact (2,4,6) false⟩ true (157/250),
   .capacity ⟨(0,4,7),[5,6,8],9,Bracket.fact (4,7,9) true⟩ false (619351/628000),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨1,0,3,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,6,8) false),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,6,9⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,2,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .mesh (0,4,7,6,5,8) true,
   .mesh (0,7,4,6,8,5) false,
   .mesh (4,0,7,8,5,6) false,
   .mesh (4,7,0,8,6,5) true,
   .mesh (7,0,4,5,8,6) true,
   .mesh (7,4,0,5,6,8) false]

def tableRRTmmmmmmmmmmmmmmmmp : List SFact := conclusions (initial ++ pathRRTmmmmmmmmmmmmmmmmp) stepsRRTmmmmmmmmmmmmmmmmp

theorem traceRRTmmmmmmmmmmmmmmmmp_checked : replay (initial ++ pathRRTmmmmmmmmmmmmmmmmp) stepsRRTmmmmmmmmmmmmmmmmp = some tableRRTmmmmmmmmmmmmmmmmp := by decide +kernel

def pathRRTmmmmmmmmmmmmmmmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (5,6,9) false,Bracket.fact (0,4,5) false,Bracket.fact (0,4,6) false,Bracket.fact (0,5,6) false,Bracket.fact (1,3,6) false,Bracket.fact (1,6,7) true]

def stepsRRTmmmmmmmmmmmmmmmp : List Step :=
  [.capacity ⟨(0,1,7),[5,6,8],9,Bracket.fact (1,7,9) true⟩ false (1),
   .capacity ⟨(0,2,4),[5],6,Bracket.fact (2,4,6) false⟩ true (157/250),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨1,0,3,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,6,9⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,2,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableRRTmmmmmmmmmmmmmmmp : List SFact := conclusions (initial ++ pathRRTmmmmmmmmmmmmmmmp) stepsRRTmmmmmmmmmmmmmmmp

theorem traceRRTmmmmmmmmmmmmmmmp_checked : replay (initial ++ pathRRTmmmmmmmmmmmmmmmp) stepsRRTmmmmmmmmmmmmmmmp = some tableRRTmmmmmmmmmmmmmmmp := by decide +kernel

def pathRRTmmmmmmmmmmmmmmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (5,6,9) false,Bracket.fact (0,4,5) false,Bracket.fact (0,4,6) false,Bracket.fact (0,5,6) false,Bracket.fact (1,3,6) true]

def stepsRRTmmmmmmmmmmmmmmp : List Step :=
  [.capacity ⟨(0,2,4),[5],6,Bracket.fact (2,4,6) false⟩ true (157/250),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,2,3,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableRRTmmmmmmmmmmmmmmp : List SFact := conclusions (initial ++ pathRRTmmmmmmmmmmmmmmp) stepsRRTmmmmmmmmmmmmmmp

theorem traceRRTmmmmmmmmmmmmmmp_checked : replay (initial ++ pathRRTmmmmmmmmmmmmmmp) stepsRRTmmmmmmmmmmmmmmp = some tableRRTmmmmmmmmmmmmmmp := by decide +kernel

def pathRRTmmmmmmmmmmmmmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (5,6,9) false,Bracket.fact (0,4,5) false,Bracket.fact (0,4,6) false,Bracket.fact (0,5,6) true]

def stepsRRTmmmmmmmmmmmmmp : List Step :=
  [.capacity ⟨(0,2,4),[5],6,Bracket.fact (2,4,6) false⟩ true (157/250),
   .capacity ⟨(0,2,6),[5],7,Bracket.fact (2,6,7) false⟩ true (142399/250000),
   .capacity ⟨(0,2,6),[5],8,Bracket.fact (2,6,8) false⟩ true (142399/250000),
   .capacity ⟨(0,2,6),[5],9,Bracket.fact (2,6,9) false⟩ true (142399/250000),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableRRTmmmmmmmmmmmmmp : List SFact := conclusions (initial ++ pathRRTmmmmmmmmmmmmmp) stepsRRTmmmmmmmmmmmmmp

theorem traceRRTmmmmmmmmmmmmmp_checked : replay (initial ++ pathRRTmmmmmmmmmmmmmp) stepsRRTmmmmmmmmmmmmmp = some tableRRTmmmmmmmmmmmmmp := by decide +kernel

def pathRRTmmmmmmmmmmmmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (5,6,9) false,Bracket.fact (0,4,5) false,Bracket.fact (0,4,6) true]

def stepsRRTmmmmmmmmmmmmp : List Step :=
  [.plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,1,2,6⟩ (Bracket.fact (4,2,6) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,1,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,1,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,2,3,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableRRTmmmmmmmmmmmmp : List SFact := conclusions (initial ++ pathRRTmmmmmmmmmmmmp) stepsRRTmmmmmmmmmmmmp

theorem traceRRTmmmmmmmmmmmmp_checked : replay (initial ++ pathRRTmmmmmmmmmmmmp) stepsRRTmmmmmmmmmmmmp = some tableRRTmmmmmmmmmmmmp := by decide +kernel

def pathRRTmmmmmmmmmmmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (5,6,9) false,Bracket.fact (0,4,5) true]

def stepsRRTmmmmmmmmmmmp : List Step :=
  [.capacity ⟨(0,1,4),[5],6,Bracket.fact (4,0,6) true⟩ false (157/250),
   .plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,6,9⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,2,3,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableRRTmmmmmmmmmmmp : List SFact := conclusions (initial ++ pathRRTmmmmmmmmmmmp) stepsRRTmmmmmmmmmmmp

theorem traceRRTmmmmmmmmmmmp_checked : replay (initial ++ pathRRTmmmmmmmmmmmp) stepsRRTmmmmmmmmmmmp = some tableRRTmmmmmmmmmmmp := by decide +kernel

def pathRRTmmmmmmmmmmpm : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (5,6,9) true,Bracket.fact (0,4,5) false]

def stepsRRTmmmmmmmmmmpm : List Step :=
  [.plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,1,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,0,2,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,2,3,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨0,1,4,5,6⟩ (Bracket.fact (0,4,6) false),
   .capacity ⟨(0,2,4),[5],6,Bracket.fact (2,4,6) false⟩ true (157/250)]

def tableRRTmmmmmmmmmmpm : List SFact := conclusions (initial ++ pathRRTmmmmmmmmmmpm) stepsRRTmmmmmmmmmmpm

theorem traceRRTmmmmmmmmmmpm_checked : replay (initial ++ pathRRTmmmmmmmmmmpm) stepsRRTmmmmmmmmmmpm = some tableRRTmmmmmmmmmmpm := by decide +kernel

def pathRRTmmmmmmmmmmpp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (5,6,9) true,Bracket.fact (0,4,5) true]

def stepsRRTmmmmmmmmmmpp : List Step :=
  [.capacity ⟨(0,1,4),[5],6,Bracket.fact (4,0,6) true⟩ false (157/250),
   .plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,2,3,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableRRTmmmmmmmmmmpp : List SFact := conclusions (initial ++ pathRRTmmmmmmmmmmpp) stepsRRTmmmmmmmmmmpp

theorem traceRRTmmmmmmmmmmpp_checked : replay (initial ++ pathRRTmmmmmmmmmmpp) stepsRRTmmmmmmmmmmpp = some tableRRTmmmmmmmmmmpp := by decide +kernel

def pathRRTmmmmmmmmmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) true]

def stepsRRTmmmmmmmmmp : List Step :=
  [.plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,1,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,3,6) false),
   .plucker ⟨5,0,3,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,6,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,3,5⟩ (Bracket.fact (6,1,3) false),
   .plucker ⟨6,0,1,3,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,2,3,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,0,5,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,1,3,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,1,6) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,4,6,8⟩ (Bracket.fact (7,4,6) true)]

def tableRRTmmmmmmmmmp : List SFact := conclusions (initial ++ pathRRTmmmmmmmmmp) stepsRRTmmmmmmmmmp

theorem traceRRTmmmmmmmmmp_checked : replay (initial ++ pathRRTmmmmmmmmmp) stepsRRTmmmmmmmmmp = some tableRRTmmmmmmmmmp := by decide +kernel

def pathRRTmmmmmmmmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) true]

def stepsRRTmmmmmmmmp : List Step :=
  [.plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,1,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,3,6) false),
   .plucker ⟨5,0,3,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,3,5⟩ (Bracket.fact (6,1,3) false),
   .plucker ⟨6,0,1,3,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,2,3,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,1,3,4,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .capacity ⟨(0,5,7),[6],8,Bracket.fact (5,7,8) true⟩ false (433351/628000),
   .plucker ⟨5,0,6,7,8⟩ (Bracket.fact (5,6,8) true),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,1,3,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨7,0,5,6,8⟩ (Bracket.fact (7,6,8) false)]

def tableRRTmmmmmmmmp : List SFact := conclusions (initial ++ pathRRTmmmmmmmmp) stepsRRTmmmmmmmmp

theorem traceRRTmmmmmmmmp_checked : replay (initial ++ pathRRTmmmmmmmmp) stepsRRTmmmmmmmmp = some tableRRTmmmmmmmmp := by decide +kernel

def pathRRTmmmmmmmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) true]

def stepsRRTmmmmmmmp : List Step :=
  [.plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,1,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,2,3,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableRRTmmmmmmmp : List SFact := conclusions (initial ++ pathRRTmmmmmmmp) stepsRRTmmmmmmmp

theorem traceRRTmmmmmmmp_checked : replay (initial ++ pathRRTmmmmmmmp) stepsRRTmmmmmmmp = some tableRRTmmmmmmmp := by decide +kernel

def pathRRTmmmmmmpmmmm : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (0,3,6) false]

def stepsRRTmmmmmmpmmmm : List Step :=
  [.capacity ⟨(0,2,3),[6],5,Bracket.fact (3,0,5) false⟩ true (140829/250000),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,2,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,2,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,2,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .capacity ⟨(3,5,7),[6],8,Bracket.fact (5,7,8) false⟩ true (106644153/157000000),
   .plucker ⟨7,0,5,6,8⟩ (Bracket.fact (7,6,8) true)]

def tableRRTmmmmmmpmmmm : List SFact := conclusions (initial ++ pathRRTmmmmmmpmmmm) stepsRRTmmmmmmpmmmm

theorem traceRRTmmmmmmpmmmm_checked : replay (initial ++ pathRRTmmmmmmpmmmm) stepsRRTmmmmmmpmmmm = some tableRRTmmmmmmpmmmm := by decide +kernel

def pathRRTmmmmmmpmmmpmmmm : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,5) false,Bracket.fact (1,3,6) false,Bracket.fact (1,6,7) false,Bracket.fact (2,6,9) false]

def stepsRRTmmmmmmpmmmpmmmm : List Step :=
  [.capacity ⟨(0,2,9),[6],7,Bracket.fact (2,9,7) false⟩ true (157/250),
   .capacity ⟨(0,2,9),[6],8,Bracket.fact (2,9,8) false⟩ true (157/250),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,6,8) false),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,5,9) false),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .capacity ⟨(0,2,4),[5],6,Bracket.fact (2,4,6) false⟩ true (157/250)]

def tableRRTmmmmmmpmmmpmmmm : List SFact := conclusions (initial ++ pathRRTmmmmmmpmmmpmmmm) stepsRRTmmmmmmpmmmpmmmm

theorem traceRRTmmmmmmpmmmpmmmm_checked : replay (initial ++ pathRRTmmmmmmpmmmpmmmm) stepsRRTmmmmmmpmmmpmmmm = some tableRRTmmmmmmpmmmpmmmm := by decide +kernel

def pathRRTmmmmmmpmmmpmmmpmmm : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,5) false,Bracket.fact (1,3,6) false,Bracket.fact (1,6,7) false,Bracket.fact (2,6,9) true,Bracket.fact (3,5,6) false,Bracket.fact (4,6,7) false,Bracket.fact (5,7,8) false]

def stepsRRTmmmmmmpmmmpmmmpmmm : List Step :=
  [.capacity ⟨(0,5,7),[8],9,Bracket.fact (5,7,9) true⟩ false (433351/628000),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,6,8) false),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,0,6,7,8⟩ (Bracket.fact (4,6,8) false),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableRRTmmmmmmpmmmpmmmpmmm : List SFact := conclusions (initial ++ pathRRTmmmmmmpmmmpmmmpmmm) stepsRRTmmmmmmpmmmpmmmpmmm

theorem traceRRTmmmmmmpmmmpmmmpmmm_checked : replay (initial ++ pathRRTmmmmmmpmmmpmmmpmmm) stepsRRTmmmmmmpmmmpmmmpmmm = some tableRRTmmmmmmpmmmpmmmpmmm := by decide +kernel

def pathRRTmmmmmmpmmmpmmmpmmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,5) false,Bracket.fact (1,3,6) false,Bracket.fact (1,6,7) false,Bracket.fact (2,6,9) true,Bracket.fact (3,5,6) false,Bracket.fact (4,6,7) false,Bracket.fact (5,7,8) true]

def stepsRRTmmmmmmpmmmpmmmpmmp : List Step :=
  [.plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,6,8) false),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,0,6,7,8⟩ (Bracket.fact (4,6,8) false),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableRRTmmmmmmpmmmpmmmpmmp : List SFact := conclusions (initial ++ pathRRTmmmmmmpmmmpmmmpmmp) stepsRRTmmmmmmpmmmpmmmpmmp

theorem traceRRTmmmmmmpmmmpmmmpmmp_checked : replay (initial ++ pathRRTmmmmmmpmmmpmmmpmmp) stepsRRTmmmmmmpmmmpmmmpmmp = some tableRRTmmmmmmpmmmpmmmpmmp := by decide +kernel

def pathRRTmmmmmmpmmmpmmmpmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,5) false,Bracket.fact (1,3,6) false,Bracket.fact (1,6,7) false,Bracket.fact (2,6,9) true,Bracket.fact (3,5,6) false,Bracket.fact (4,6,7) true]

def stepsRRTmmmmmmpmmmpmmmpmp : List Step :=
  [.plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,6,8) false),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,5,9) false),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .mesh (0,4,7,6,5,8) true,
   .mesh (0,7,4,6,8,5) false,
   .mesh (4,0,7,8,5,6) false,
   .mesh (4,7,0,8,6,5) true,
   .mesh (7,0,4,5,8,6) true,
   .mesh (7,4,0,5,6,8) false]

def tableRRTmmmmmmpmmmpmmmpmp : List SFact := conclusions (initial ++ pathRRTmmmmmmpmmmpmmmpmp) stepsRRTmmmmmmpmmmpmmmpmp

theorem traceRRTmmmmmmpmmmpmmmpmp_checked : replay (initial ++ pathRRTmmmmmmpmmmpmmmpmp) stepsRRTmmmmmmpmmmpmmmpmp = some tableRRTmmmmmmpmmmpmmmpmp := by decide +kernel

def pathRRTmmmmmmpmmmpmmmpp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,5) false,Bracket.fact (1,3,6) false,Bracket.fact (1,6,7) false,Bracket.fact (2,6,9) true,Bracket.fact (3,5,6) true]

def stepsRRTmmmmmmpmmmpmmmpp : List Step :=
  [.plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,6,8) false),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .capacity ⟨(3,5,7),[6],8,Bracket.fact (5,7,8) false⟩ true (106644153/157000000)]

def tableRRTmmmmmmpmmmpmmmpp : List SFact := conclusions (initial ++ pathRRTmmmmmmpmmmpmmmpp) stepsRRTmmmmmmpmmmpmmmpp

theorem traceRRTmmmmmmpmmmpmmmpp_checked : replay (initial ++ pathRRTmmmmmmpmmmpmmmpp) stepsRRTmmmmmmpmmmpmmmpp = some tableRRTmmmmmmpmmmpmmmpp := by decide +kernel

def pathRRTmmmmmmpmmmpmmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,5) false,Bracket.fact (1,3,6) false,Bracket.fact (1,6,7) true]

def stepsRRTmmmmmmpmmmpmmp : List Step :=
  [.capacity ⟨(0,1,7),[5,6,8],9,Bracket.fact (1,7,9) true⟩ false (1),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,6,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,5,9) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .capacity ⟨(0,2,4),[5],6,Bracket.fact (2,4,6) false⟩ true (157/250)]

def tableRRTmmmmmmpmmmpmmp : List SFact := conclusions (initial ++ pathRRTmmmmmmpmmmpmmp) stepsRRTmmmmmmpmmmpmmp

theorem traceRRTmmmmmmpmmmpmmp_checked : replay (initial ++ pathRRTmmmmmmpmmmpmmp) stepsRRTmmmmmmpmmmpmmp = some tableRRTmmmmmmpmmmpmmp := by decide +kernel

def pathRRTmmmmmmpmmmpmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,5) false,Bracket.fact (1,3,6) true]

def stepsRRTmmmmmmpmmmpmp : List Step :=
  [.plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,3,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,5,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .capacity ⟨(0,2,4),[5],6,Bracket.fact (2,4,6) false⟩ true (157/250)]

def tableRRTmmmmmmpmmmpmp : List SFact := conclusions (initial ++ pathRRTmmmmmmpmmmpmp) stepsRRTmmmmmmpmmmpmp

theorem traceRRTmmmmmmpmmmpmp_checked : replay (initial ++ pathRRTmmmmmmpmmmpmp) stepsRRTmmmmmmpmmmpmp = some tableRRTmmmmmmpmmmpmp := by decide +kernel

def pathRRTmmmmmmpmmmpp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,5) true]

def stepsRRTmmmmmmpmmmpp : List Step :=
  [.capacity ⟨(0,1,4),[5],6,Bracket.fact (4,0,6) true⟩ false (157/250),
   .plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,5,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableRRTmmmmmmpmmmpp : List SFact := conclusions (initial ++ pathRRTmmmmmmpmmmpp) stepsRRTmmmmmmpmmmpp

theorem traceRRTmmmmmmpmmmpp_checked : replay (initial ++ pathRRTmmmmmmpmmmpp) stepsRRTmmmmmmpmmmpp = some tableRRTmmmmmmpmmmpp := by decide +kernel

def pathRRTmmmmmmpmmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) false,Bracket.fact (5,6,8) true]

def stepsRRTmmmmmmpmmp : List Step :=
  [.plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,2,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,2,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,2,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,3,6) false),
   .plucker ⟨5,0,3,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,6,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,0,4,5,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,5,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,1,2,3,5⟩ (Bracket.fact (6,1,3) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,1,6) true),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨7,0,4,6,8⟩ (Bracket.fact (7,4,6) true)]

def tableRRTmmmmmmpmmp : List SFact := conclusions (initial ++ pathRRTmmmmmmpmmp) stepsRRTmmmmmmpmmp

theorem traceRRTmmmmmmpmmp_checked : replay (initial ++ pathRRTmmmmmmpmmp) stepsRRTmmmmmmpmmp = some tableRRTmmmmmmpmmp := by decide +kernel

def pathRRTmmmmmmpmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (5,6,7) true]

def stepsRRTmmmmmmpmp : List Step :=
  [.plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,2,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,2,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,2,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,3,6) false),
   .plucker ⟨5,0,3,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,4,5,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨6,1,2,3,5⟩ (Bracket.fact (6,1,3) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .capacity ⟨(0,5,7),[6],8,Bracket.fact (5,7,8) true⟩ false (433351/628000),
   .plucker ⟨5,0,6,7,8⟩ (Bracket.fact (5,6,8) true),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,0,4,5,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨7,0,5,6,8⟩ (Bracket.fact (7,6,8) false)]

def tableRRTmmmmmmpmp : List SFact := conclusions (initial ++ pathRRTmmmmmmpmp) stepsRRTmmmmmmpmp

theorem traceRRTmmmmmmpmp_checked : replay (initial ++ pathRRTmmmmmmpmp) stepsRRTmmmmmmpmp = some tableRRTmmmmmmpmp := by decide +kernel

def pathRRTmmmmmmpp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) true]

def stepsRRTmmmmmmpp : List Step :=
  [.plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,2,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,2,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,2,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,4,5⟩ (Bracket.fact (6,4,5) true),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,5,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableRRTmmmmmmpp : List SFact := conclusions (initial ++ pathRRTmmmmmmpp) stepsRRTmmmmmmpp

theorem traceRRTmmmmmmpp_checked : replay (initial ++ pathRRTmmmmmmpp) stepsRRTmmmmmmpp = some tableRRTmmmmmmpp := by decide +kernel

def pathRRTmmmmmpmmm : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (0,3,5) false]

def stepsRRTmmmmmpmmm : List Step :=
  [.capacity ⟨(0,2,3),[5],6,Bracket.fact (3,0,6) false⟩ true (140829/250000),
   .capacity ⟨(0,2,9),[5],7,Bracket.fact (2,9,7) false⟩ true (157/250),
   .capacity ⟨(0,2,9),[5],8,Bracket.fact (2,9,8) false⟩ true (157/250),
   .plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,2,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,1,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,2,3,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,5,9) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableRRTmmmmmpmmm : List SFact := conclusions (initial ++ pathRRTmmmmmpmmm) stepsRRTmmmmmpmmm

theorem traceRRTmmmmmpmmm_checked : replay (initial ++ pathRRTmmmmmpmmm) stepsRRTmmmmmpmmm = some tableRRTmmmmmpmmm := by decide +kernel

def pathRRTmmmmmpmmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) false,Bracket.fact (0,3,5) true]

def stepsRRTmmmmmpmmp : List Step :=
  [.capacity ⟨(0,2,9),[5],7,Bracket.fact (2,9,7) false⟩ true (157/250),
   .capacity ⟨(0,2,9),[5],8,Bracket.fact (2,9,8) false⟩ true (157/250),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,1,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,2,3,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,5,9) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableRRTmmmmmpmmp : List SFact := conclusions (initial ++ pathRRTmmmmmpmmp) stepsRRTmmmmmpmmp

theorem traceRRTmmmmmpmmp_checked : replay (initial ++ pathRRTmmmmmpmmp) stepsRRTmmmmmpmmp = some tableRRTmmmmmpmmp := by decide +kernel

def pathRRTmmmmmpmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) false,Bracket.fact (1,7,8) true]

def stepsRRTmmmmmpmp : List Step :=
  [.capacity ⟨(0,2,9),[5],7,Bracket.fact (2,9,7) false⟩ true (157/250),
   .capacity ⟨(0,2,9),[5],8,Bracket.fact (2,9,8) false⟩ true (157/250),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,1,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,2,3,5⟩ (Bracket.fact (6,3,5) false),
   .plucker ⟨6,0,2,3,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,5,9) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableRRTmmmmmpmp : List SFact := conclusions (initial ++ pathRRTmmmmmpmp) stepsRRTmmmmmpmp

theorem traceRRTmmmmmpmp_checked : replay (initial ++ pathRRTmmmmmpmp) stepsRRTmmmmmpmp = some tableRRTmmmmmpmp := by decide +kernel

def pathRRTmmmmmppm : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false]

def stepsRRTmmmmmppm : List Step :=
  [.capacity ⟨(0,2,9),[5],6,Bracket.fact (2,9,6) false⟩ true (157/250),
   .capacity ⟨(0,2,9),[5],7,Bracket.fact (2,9,7) false⟩ true (157/250),
   .capacity ⟨(0,2,9),[5],8,Bracket.fact (2,9,8) false⟩ true (157/250),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) false),
   .plucker ⟨3,2,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,2,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,2,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,1,2,5,9⟩ (Bracket.fact (6,5,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableRRTmmmmmppm : List SFact := conclusions (initial ++ pathRRTmmmmmppm) stepsRRTmmmmmppm

theorem traceRRTmmmmmppm_checked : replay (initial ++ pathRRTmmmmmppm) stepsRRTmmmmmppm = some tableRRTmmmmmppm := by decide +kernel

def pathRRTmmmmmppp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,5,9) true,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) true]

def stepsRRTmmmmmppp : List Step :=
  [.capacity ⟨(0,2,9),[5],6,Bracket.fact (2,9,6) false⟩ true (157/250),
   .capacity ⟨(0,2,9),[5],7,Bracket.fact (2,9,7) false⟩ true (157/250),
   .capacity ⟨(0,2,9),[5],8,Bracket.fact (2,9,8) false⟩ true (157/250),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) false),
   .plucker ⟨3,2,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,2,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,2,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,1,2,5,9⟩ (Bracket.fact (6,5,9) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableRRTmmmmmppp : List SFact := conclusions (initial ++ pathRRTmmmmmppp) stepsRRTmmmmmppp

theorem traceRRTmmmmmppp_checked : replay (initial ++ pathRRTmmmmmppp) stepsRRTmmmmmppp = some tableRRTmmmmmppp := by decide +kernel

def pathRRTmmmmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) false,Bracket.fact (0,6,8) true]

def stepsRRTmmmmp : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) false),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,2,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,0,2,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,2,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,1,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,2,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,1,3,5⟩ (Bracket.fact (6,3,5) true),
   .plucker ⟨6,0,1,4,5⟩ (Bracket.fact (6,4,5) true),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,5,9) false),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,4,6,8⟩ (Bracket.fact (7,4,6) true),
   .plucker ⟨7,0,4,6,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false),
   .capacity ⟨(0,2,3),[6],5,Bracket.fact (3,0,5) false⟩ true (140829/250000)]

def tableRRTmmmmp : List SFact := conclusions (initial ++ pathRRTmmmmp) stepsRRTmmmmp

theorem traceRRTmmmmp_checked : replay (initial ++ pathRRTmmmmp) stepsRRTmmmmp = some tableRRTmmmmp := by decide +kernel

def pathRRTmmmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) false,Bracket.fact (0,5,8) true]

def stepsRRTmmmp : List Step :=
  [.plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,5) false),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,5,8⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,2,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,2,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,2,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,1,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false),
   .capacity ⟨(0,2,3),[5],6,Bracket.fact (3,0,6) false⟩ true (140829/250000),
   .capacity ⟨(0,2,8),[5],6,Bracket.fact (8,0,6) false⟩ true (207719321/540750000),
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨3,0,2,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,6,8) false)]

def tableRRTmmmp : List SFact := conclusions (initial ++ pathRRTmmmp) stepsRRTmmmp

theorem traceRRTmmmp_checked : replay (initial ++ pathRRTmmmp) stepsRRTmmmp = some tableRRTmmmp := by decide +kernel

def pathRRTmmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) false,Bracket.fact (0,6,7) true]

def stepsRRTmmp : List Step :=
  [.plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,6) false),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,6,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,2,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,0,2,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,0,2,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,0,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,1,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,2,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,1,3,5⟩ (Bracket.fact (6,3,5) true),
   .plucker ⟨6,0,1,4,5⟩ (Bracket.fact (6,4,5) true),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,5,9) false),
   .plucker ⟨6,0,3,4,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,2,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false),
   .capacity ⟨(0,2,3),[6],5,Bracket.fact (3,0,5) false⟩ true (140829/250000),
   .capacity ⟨(0,2,8),[6],5,Bracket.fact (8,0,5) false⟩ true (207719321/540750000),
   .capacity ⟨(2,5,7),[6],8,Bracket.fact (5,7,8) true⟩ false (34090543187/56598500000)]

def tableRRTmmp : List SFact := conclusions (initial ++ pathRRTmmp) stepsRRTmmp

theorem traceRRTmmp_checked : replay (initial ++ pathRRTmmp) stepsRRTmmp = some tableRRTmmp := by decide +kernel

def pathRRTmp : List SFact := [Bracket.fact (4,7,8) false,Bracket.fact (0,5,7) true]

def stepsRRTmp : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) false),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,2,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,2,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,2,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,1,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) false),
   .capacity ⟨(0,2,3),[5],6,Bracket.fact (3,0,6) false⟩ true (140829/250000),
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (7,0,6) false⟩ true (57734709/180250000),
   .capacity ⟨(0,2,8),[5],6,Bracket.fact (8,0,6) false⟩ true (207719321/540750000),
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨3,0,2,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,6,8) false)]

def tableRRTmp : List SFact := conclusions (initial ++ pathRRTmp) stepsRRTmp

theorem traceRRTmp_checked : replay (initial ++ pathRRTmp) stepsRRTmp = some tableRRTmp := by decide +kernel

def pathRRTpm : List SFact := [Bracket.fact (4,7,8) true,Bracket.fact (7,8,9) false]

def stepsRRTpm : List Step :=
  [.plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,2,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,2,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,2,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,1,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,1,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,1,2,5,8⟩ (Bracket.fact (7,5,8) false)]

def tableRRTpm : List SFact := conclusions (initial ++ pathRRTpm) stepsRRTpm

theorem traceRRTpm_checked : replay (initial ++ pathRRTpm) stepsRRTpm = some tableRRTpm := by decide +kernel

def pathRRTpp : List SFact := [Bracket.fact (4,7,8) true,Bracket.fact (7,8,9) true]

def stepsRRTpp : List Step :=
  [.capacity ⟨(3,7,9),[8],1,Bracket.fact (7,9,1) true⟩ false (311605061/667250000),
   .capacity ⟨(3,7,9),[8],2,Bracket.fact (7,9,2) true⟩ false (311605061/667250000),
   .capacity ⟨(3,7,9),[8],4,Bracket.fact (7,9,4) true⟩ false (311605061/667250000),
   .capacity ⟨(3,7,9),[8],5,Bracket.fact (7,9,5) true⟩ false (311605061/667250000),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,3,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨2,0,3,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,2,4,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨3,2,4,6,8⟩ (Bracket.fact (3,6,8) true),
   .plucker ⟨3,2,4,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨4,1,3,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨5,1,3,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,1,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .capacity ⟨(3,7,9),[8],6,Bracket.fact (7,9,6) true⟩ false (311605061/667250000),
   .plucker ⟨7,2,6,8,9⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨9,3,6,7,8⟩ (Bracket.fact (9,6,8) true)]

def tableRRTpp : List SFact := conclusions (initial ++ pathRRTpp) stepsRRTpp

theorem traceRRTpp_checked : replay (initial ++ pathRRTpp) stepsRRTpp = some tableRRTpp := by decide +kernel

def path : ℕ → List SFact
  | 0 => pathRRTmmmmmmmmmmmmmmmmm
  | 1 => pathRRTmmmmmmmmmmmmmmmmp
  | 2 => pathRRTmmmmmmmmmmmmmmmp
  | 3 => pathRRTmmmmmmmmmmmmmmp
  | 4 => pathRRTmmmmmmmmmmmmmp
  | 5 => pathRRTmmmmmmmmmmmmp
  | 6 => pathRRTmmmmmmmmmmmp
  | 7 => pathRRTmmmmmmmmmmpm
  | 8 => pathRRTmmmmmmmmmmpp
  | 9 => pathRRTmmmmmmmmmp
  | 10 => pathRRTmmmmmmmmp
  | 11 => pathRRTmmmmmmmp
  | 12 => pathRRTmmmmmmpmmmm
  | 13 => pathRRTmmmmmmpmmmpmmmm
  | 14 => pathRRTmmmmmmpmmmpmmmpmmm
  | 15 => pathRRTmmmmmmpmmmpmmmpmmp
  | 16 => pathRRTmmmmmmpmmmpmmmpmp
  | 17 => pathRRTmmmmmmpmmmpmmmpp
  | 18 => pathRRTmmmmmmpmmmpmmp
  | 19 => pathRRTmmmmmmpmmmpmp
  | 20 => pathRRTmmmmmmpmmmpp
  | 21 => pathRRTmmmmmmpmmp
  | 22 => pathRRTmmmmmmpmp
  | 23 => pathRRTmmmmmmpp
  | 24 => pathRRTmmmmmpmmm
  | 25 => pathRRTmmmmmpmmp
  | 26 => pathRRTmmmmmpmp
  | 27 => pathRRTmmmmmppm
  | 28 => pathRRTmmmmmppp
  | 29 => pathRRTmmmmp
  | 30 => pathRRTmmmp
  | 31 => pathRRTmmp
  | 32 => pathRRTmp
  | 33 => pathRRTpm
  | 34 => pathRRTpp
  | _ => []

def tree : Cover.Tree Pentagon.Split :=
  .node ⟨(4,7,8),by decide⟩ [
    .node ⟨(0,5,7),by decide⟩ [
      .node ⟨(0,6,7),by decide⟩ [
        .node ⟨(0,5,8),by decide⟩ [
          .node ⟨(0,6,8),by decide⟩ [
            .node ⟨(0,5,9),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(1,7,8),by decide⟩ [
                  .node ⟨(5,6,7),by decide⟩ [
                    .node ⟨(5,6,8),by decide⟩ [
                      .node ⟨(5,6,9),by decide⟩ [
                        .node ⟨(0,4,5),by decide⟩ [
                          .node ⟨(0,4,6),by decide⟩ [
                            .node ⟨(0,5,6),by decide⟩ [
                              .node ⟨(1,3,6),by decide⟩ [
                                .node ⟨(1,6,7),by decide⟩ [
                                  .node ⟨(4,6,7),by decide⟩ [
                                    .closed 0,
                                    .closed 1],
                                  .closed 2],
                                .closed 3],
                              .closed 4],
                            .closed 5],
                          .closed 6],
                        .node ⟨(0,4,5),by decide⟩ [
                          .closed 7,
                          .closed 8]],
                      .closed 9],
                    .closed 10],
                  .closed 11],
                .node ⟨(1,7,8),by decide⟩ [
                  .node ⟨(5,6,7),by decide⟩ [
                    .node ⟨(5,6,8),by decide⟩ [
                      .node ⟨(0,3,6),by decide⟩ [
                        .closed 12,
                        .node ⟨(0,4,5),by decide⟩ [
                          .node ⟨(1,3,6),by decide⟩ [
                            .node ⟨(1,6,7),by decide⟩ [
                              .node ⟨(2,6,9),by decide⟩ [
                                .closed 13,
                                .node ⟨(3,5,6),by decide⟩ [
                                  .node ⟨(4,6,7),by decide⟩ [
                                    .node ⟨(5,7,8),by decide⟩ [
                                      .closed 14,
                                      .closed 15],
                                    .closed 16],
                                  .closed 17]],
                              .closed 18],
                            .closed 19],
                          .closed 20]],
                      .closed 21],
                    .closed 22],
                  .closed 23]],
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(1,7,8),by decide⟩ [
                  .node ⟨(0,3,5),by decide⟩ [
                    .closed 24,
                    .closed 25],
                  .closed 26],
                .node ⟨(1,7,8),by decide⟩ [
                  .closed 27,
                  .closed 28]]],
            .closed 29],
          .closed 30],
        .closed 31],
      .closed 32],
    .node ⟨(7,8,9),by decide⟩ [
      .closed 33,
      .closed 34]]

end Heilbronn.Ten.OneCorner.LowerCentralSidePairTop
