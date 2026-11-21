module

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.SignReplay
public import Heilbronn.Ten.OneCorner.Pentagon.CaseTypes

/-! The 57 sign splits and the actual triangle deductions of the 58 terminal cases. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

open Cover SignTrace
open LowerCentralSidePair (SignStep signConclusions)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pathrmmmmmmmmmmm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) false), (Bracket.fact (0,5,7) false), (Bracket.fact (0,6,8) false), (Bracket.fact (2,5,8) false), (Bracket.fact (2,6,9) false)]

def tracermmmmmmmmmmm : List SignStep :=
  [.outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨1,0,3,5,8⟩ (Bracket.fact (1,5,8) true),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,5,9⟩ (Bracket.fact (2,5,9) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,1,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true)]

def tablermmmmmmmmmmm : List SFact := signConclusions (initial ++ pathrmmmmmmmmmmm) tracermmmmmmmmmmm

theorem replayrmmmmmmmmmmm : replaySigns (initial ++ pathrmmmmmmmmmmm) tracermmmmmmmmmmm = some tablermmmmmmmmmmm := by decide +kernel

def pathrmmmmmmmmmmp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) false), (Bracket.fact (0,5,7) false), (Bracket.fact (0,6,8) false), (Bracket.fact (2,5,8) false), (Bracket.fact (2,6,9) true)]

def tracermmmmmmmmmmp : List SignStep :=
  [.outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨1,0,3,5,8⟩ (Bracket.fact (1,5,8) true),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,5,9⟩ (Bracket.fact (2,5,9) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,1,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true)]

def tablermmmmmmmmmmp : List SFact := signConclusions (initial ++ pathrmmmmmmmmmmp) tracermmmmmmmmmmp

theorem replayrmmmmmmmmmmp : replaySigns (initial ++ pathrmmmmmmmmmmp) tracermmmmmmmmmmp = some tablermmmmmmmmmmp := by decide +kernel

def pathrmmmmmmmmmpm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) false), (Bracket.fact (0,5,7) false), (Bracket.fact (0,6,8) false), (Bracket.fact (2,5,8) true), (Bracket.fact (2,6,9) false)]

def tracermmmmmmmmmpm : List SignStep :=
  [.outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .outside (.capacity [5] true (89947/157000) .box) ⟨(2,3,8),[],6,(Bracket.fact (8,2,6) false)⟩,
   .plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨1,0,3,5,8⟩ (Bracket.fact (1,5,8) true),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,5,9⟩ (Bracket.fact (2,5,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,1,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true)]

def tablermmmmmmmmmpm : List SFact := signConclusions (initial ++ pathrmmmmmmmmmpm) tracermmmmmmmmmpm

theorem replayrmmmmmmmmmpm : replaySigns (initial ++ pathrmmmmmmmmmpm) tracermmmmmmmmmpm = some tablermmmmmmmmmpm := by decide +kernel

def pathrmmmmmmmmmpp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) false), (Bracket.fact (0,5,7) false), (Bracket.fact (0,6,8) false), (Bracket.fact (2,5,8) true), (Bracket.fact (2,6,9) true)]

def tracermmmmmmmmmpp : List SignStep :=
  [.outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .outside (.capacity [5] true (89947/157000) .box) ⟨(2,3,8),[],6,(Bracket.fact (8,2,6) false)⟩,
   .plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨1,0,3,5,8⟩ (Bracket.fact (1,5,8) true),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,5,9⟩ (Bracket.fact (2,5,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,1,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true)]

def tablermmmmmmmmmpp : List SFact := signConclusions (initial ++ pathrmmmmmmmmmpp) tracermmmmmmmmmpp

theorem replayrmmmmmmmmmpp : replaySigns (initial ++ pathrmmmmmmmmmpp) tracermmmmmmmmmpp = some tablermmmmmmmmmpp := by decide +kernel

def pathrmmmmmmmmpm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) false), (Bracket.fact (0,5,7) false), (Bracket.fact (0,6,8) true), (Bracket.fact (2,5,8) false)]

def tracermmmmmmmmpm : List SignStep :=
  [.outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨1,0,3,5,8⟩ (Bracket.fact (1,5,8) true),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,5,9⟩ (Bracket.fact (2,5,9) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,1,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,2,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true)]

def tablermmmmmmmmpm : List SFact := signConclusions (initial ++ pathrmmmmmmmmpm) tracermmmmmmmmpm

theorem replayrmmmmmmmmpm : replaySigns (initial ++ pathrmmmmmmmmpm) tracermmmmmmmmpm = some tablermmmmmmmmpm := by decide +kernel

def pathrmmmmmmmmppm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) false), (Bracket.fact (0,5,7) false), (Bracket.fact (0,6,8) true), (Bracket.fact (2,5,8) true), (Bracket.fact (2,6,9) false)]

def tracermmmmmmmmppm : List SignStep :=
  [.outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .outside (.capacity [5] true (89947/157000) .box) ⟨(2,3,8),[],6,(Bracket.fact (8,2,6) false)⟩,
   .plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨1,0,3,5,8⟩ (Bracket.fact (1,5,8) true),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,5,9⟩ (Bracket.fact (2,5,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,1,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,4,8,9⟩ (Bracket.fact (6,8,9) true)]

def tablermmmmmmmmppm : List SFact := signConclusions (initial ++ pathrmmmmmmmmppm) tracermmmmmmmmppm

theorem replayrmmmmmmmmppm : replaySigns (initial ++ pathrmmmmmmmmppm) tracermmmmmmmmppm = some tablermmmmmmmmppm := by decide +kernel

def pathrmmmmmmmmppp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) false), (Bracket.fact (0,5,7) false), (Bracket.fact (0,6,8) true), (Bracket.fact (2,5,8) true), (Bracket.fact (2,6,9) true)]

def tracermmmmmmmmppp : List SignStep :=
  [.outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .outside (.capacity [5] true (89947/157000) .box) ⟨(2,3,8),[],6,(Bracket.fact (8,2,6) false)⟩,
   .plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨1,0,3,5,8⟩ (Bracket.fact (1,5,8) true),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,5,9⟩ (Bracket.fact (2,5,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,1,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,8,9) true)]

def tablermmmmmmmmppp : List SFact := signConclusions (initial ++ pathrmmmmmmmmppp) tracermmmmmmmmppp

theorem replayrmmmmmmmmppp : replaySigns (initial ++ pathrmmmmmmmmppp) tracermmmmmmmmppp = some tablermmmmmmmmppp := by decide +kernel

def pathrmmmmmmmp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) false), (Bracket.fact (0,5,7) true)]

def tracermmmmmmmp : List SignStep :=
  [.outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (21/50) .sidePair) ⟨(0,2,7),[],6,(Bracket.fact (7,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨1,0,3,5,8⟩ (Bracket.fact (1,5,8) true),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,5,9⟩ (Bracket.fact (2,5,9) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,2,7⟩ (Bracket.fact (5,1,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨5,0,2,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,1,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,1,4,8,9⟩ (Bracket.fact (6,8,9) true)]

def tablermmmmmmmp : List SFact := signConclusions (initial ++ pathrmmmmmmmp) tracermmmmmmmp

theorem replayrmmmmmmmp : replaySigns (initial ++ pathrmmmmmmmp) tracermmmmmmmp = some tablermmmmmmmp := by decide +kernel

def pathrmmmmmmpmmm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) false), (Bracket.fact (1,5,7) false), (Bracket.fact (1,6,7) false)]

def tracermmmmmmpmmm : List SignStep :=
  [.outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨1,0,3,5,8⟩ (Bracket.fact (1,5,8) true),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,5,9⟩ (Bracket.fact (2,5,9) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,2,7⟩ (Bracket.fact (5,0,7) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true)]

def tablermmmmmmpmmm : List SFact := signConclusions (initial ++ pathrmmmmmmpmmm) tracermmmmmmpmmm

theorem replayrmmmmmmpmmm : replaySigns (initial ++ pathrmmmmmmpmmm) tracermmmmmmpmmm = some tablermmmmmmpmmm := by decide +kernel

def pathrmmmmmmpmmpmmm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) false), (Bracket.fact (1,5,7) false), (Bracket.fact (1,6,7) true), (Bracket.fact (2,5,8) false), (Bracket.fact (2,6,9) false), (Bracket.fact (4,5,7) false)]

def tracermmmmmmpmmpmmm : List SignStep :=
  [.outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .outside (.capacity [5] true (2809571/5688000) .box) ⟨(3,4,7),[],6,(Bracket.fact (4,7,6) false)⟩,
   .plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨1,0,3,5,8⟩ (Bracket.fact (1,5,8) true),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,5,9⟩ (Bracket.fact (2,5,9) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,5,9) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨5,0,1,2,7⟩ (Bracket.fact (5,0,7) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,2,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true)]

def tablermmmmmmpmmpmmm : List SFact := signConclusions (initial ++ pathrmmmmmmpmmpmmm) tracermmmmmmpmmpmmm

theorem replayrmmmmmmpmmpmmm : replaySigns (initial ++ pathrmmmmmmpmmpmmm) tracermmmmmmpmmpmmm = some tablermmmmmmpmmpmmm := by decide +kernel

def pathrmmmmmmpmmpmmpm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) false), (Bracket.fact (1,5,7) false), (Bracket.fact (1,6,7) true), (Bracket.fact (2,5,8) false), (Bracket.fact (2,6,9) false), (Bracket.fact (4,5,7) true), (Bracket.fact (5,7,9) false)]

def tracermmmmmmpmmpmmpm : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 3 8 true) ⟨(0,2,6),[],8,(Bracket.fact (2,6,8) false)⟩,
   .outside (.support 4 9 true) ⟨(0,5,7),[],9,(Bracket.fact (0,5,9) true)⟩,
   .outside (.support 7 3 true) ⟨(0,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,6),[],7,(Bracket.fact (4,6,7) true)⟩,
   .outside (.support 2 7 true) ⟨(1,6,9),[],7,(Bracket.fact (6,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(2,5,7),[],8,(Bracket.fact (5,7,8) true)⟩,
   .outside (.support 4 9 true) ⟨(2,5,7),[],9,(Bracket.fact (2,5,9) true)⟩,
   .outside (.support 3 8 true) ⟨(2,6,7),[],8,(Bracket.fact (6,7,8) true)⟩,
   .outside (.support 4 9 true) ⟨(2,6,8),[],9,(Bracket.fact (6,8,9) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,6,8),[],0,(Bracket.fact (3,6,0) true)⟩,
   .outside (.support 9 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],0,(Bracket.fact (6,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],2,(Bracket.fact (4,6,2) true)⟩,
   .outside (.support 0 2 true) ⟨(5,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 4 9 true) ⟨(5,6,7),[],9,(Bracket.fact (5,6,9) false)⟩,
   .outside (.support 0 2 true) ⟨(5,6,9),[],2,(Bracket.fact (5,6,2) true)⟩,
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false)]

def tablermmmmmmpmmpmmpm : List SFact := signConclusions (initial ++ pathrmmmmmmpmmpmmpm) tracermmmmmmpmmpmmpm

theorem replayrmmmmmmpmmpmmpm : replaySigns (initial ++ pathrmmmmmmpmmpmmpm) tracermmmmmmpmmpmmpm = some tablermmmmmmpmmpmmpm := by decide +kernel

def pathrmmmmmmpmmpmmpp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) false), (Bracket.fact (1,5,7) false), (Bracket.fact (1,6,7) true), (Bracket.fact (2,5,8) false), (Bracket.fact (2,6,9) false), (Bracket.fact (4,5,7) true), (Bracket.fact (5,7,9) true)]

def tracermmmmmmpmmpmmpp : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 3 8 true) ⟨(0,2,6),[],8,(Bracket.fact (2,6,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,6),[],7,(Bracket.fact (4,6,7) true)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,9),[],7,(Bracket.fact (6,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(2,5,7),[],8,(Bracket.fact (5,7,8) true)⟩,
   .outside (.support 3 8 true) ⟨(2,6,7),[],8,(Bracket.fact (6,7,8) true)⟩,
   .outside (.support 4 9 true) ⟨(2,6,8),[],9,(Bracket.fact (6,8,9) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(3,6,8),[],0,(Bracket.fact (3,6,0) true)⟩,
   .outside (.support 9 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],0,(Bracket.fact (6,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],2,(Bracket.fact (4,6,2) true)⟩,
   .outside (.support 0 2 true) ⟨(5,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false)]

def tablermmmmmmpmmpmmpp : List SFact := signConclusions (initial ++ pathrmmmmmmpmmpmmpp) tracermmmmmmpmmpmmpp

theorem replayrmmmmmmpmmpmmpp : replaySigns (initial ++ pathrmmmmmmpmmpmmpp) tracermmmmmmpmmpmmpp = some tablermmmmmmpmmpmmpp := by decide +kernel

def pathrmmmmmmpmmpmpm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) false), (Bracket.fact (1,5,7) false), (Bracket.fact (1,6,7) true), (Bracket.fact (2,5,8) false), (Bracket.fact (2,6,9) true), (Bracket.fact (4,5,7) false)]

def tracermmmmmmpmmpmpm : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 3 8 true) ⟨(0,2,6),[],8,(Bracket.fact (2,6,8) false)⟩,
   .outside (.support 4 9 true) ⟨(0,2,6),[],9,(Bracket.fact (6,0,9) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,6),[],7,(Bracket.fact (4,6,7) true)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,9),[],7,(Bracket.fact (6,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(2,5,7),[],8,(Bracket.fact (5,7,8) true)⟩,
   .outside (.support 3 8 true) ⟨(2,6,7),[],8,(Bracket.fact (6,7,8) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(3,6,8),[],0,(Bracket.fact (3,6,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,6,8),[],9,(Bracket.fact (6,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 2 7 true) ⟨(4,5,9),[],7,(Bracket.fact (5,9,7) true)⟩,
   .outside (.support 0 2 true) ⟨(5,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 8 4 true) ⟨(5,6,7),[],4,(Bracket.fact (5,6,4) false)⟩,
   .outside (.support 4 9 true) ⟨(5,6,7),[],9,(Bracket.fact (5,6,9) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false)]

def tablermmmmmmpmmpmpm : List SFact := signConclusions (initial ++ pathrmmmmmmpmmpmpm) tracermmmmmmpmmpmpm

theorem replayrmmmmmmpmmpmpm : replaySigns (initial ++ pathrmmmmmmpmmpmpm) tracermmmmmmpmmpmpm = some tablermmmmmmpmmpmpm := by decide +kernel

def pathrmmmmmmpmmpmpp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) false), (Bracket.fact (1,5,7) false), (Bracket.fact (1,6,7) true), (Bracket.fact (2,5,8) false), (Bracket.fact (2,6,9) true), (Bracket.fact (4,5,7) true)]

def tracermmmmmmpmmpmpp : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 3 8 true) ⟨(0,2,6),[],8,(Bracket.fact (2,6,8) false)⟩,
   .outside (.support 4 9 true) ⟨(0,2,6),[],9,(Bracket.fact (6,0,9) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,6),[],7,(Bracket.fact (4,6,7) true)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,9),[],7,(Bracket.fact (6,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(2,5,7),[],8,(Bracket.fact (5,7,8) true)⟩,
   .outside (.support 3 8 true) ⟨(2,6,7),[],8,(Bracket.fact (6,7,8) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(3,6,8),[],0,(Bracket.fact (3,6,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,6,8),[],9,(Bracket.fact (6,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 0 2 true) ⟨(5,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false)]

def tablermmmmmmpmmpmpp : List SFact := signConclusions (initial ++ pathrmmmmmmpmmpmpp) tracermmmmmmpmmpmpp

theorem replayrmmmmmmpmmpmpp : replaySigns (initial ++ pathrmmmmmmpmmpmpp) tracermmmmmmpmmpmpp = some tablermmmmmmpmmpmpp := by decide +kernel

def pathrmmmmmmpmmpp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) false), (Bracket.fact (1,5,7) false), (Bracket.fact (1,6,7) true), (Bracket.fact (2,5,8) true)]

def tracermmmmmmpmmpp : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 3 8 true) ⟨(0,2,5),[],8,(Bracket.fact (5,0,8) false)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 3 8 true) ⟨(0,2,6),[],8,(Bracket.fact (2,6,8) false)⟩,
   .outside (.support 3 8 true) ⟨(0,5,6),[],8,(Bracket.fact (5,6,8) false)⟩,
   .outside (.support 3 8 true) ⟨(1,2,5),[],8,(Bracket.fact (5,1,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,6),[],7,(Bracket.fact (4,6,7) true)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(1,5,9),[],8,(Bracket.fact (5,9,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,9),[],7,(Bracket.fact (6,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(2,6,7),[],8,(Bracket.fact (6,7,8) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(3,6,8),[],0,(Bracket.fact (3,6,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,6,8),[],9,(Bracket.fact (6,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],0,(Bracket.fact (6,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(5,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 0 2 true) ⟨(5,6,8),[],2,(Bracket.fact (5,6,2) true)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false)]

def tablermmmmmmpmmpp : List SFact := signConclusions (initial ++ pathrmmmmmmpmmpp) tracermmmmmmpmmpp

theorem replayrmmmmmmpmmpp : replaySigns (initial ++ pathrmmmmmmpmmpp) tracermmmmmmpmmpp = some tablermmmmmmpmmpp := by decide +kernel

def pathrmmmmmmpmp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) false), (Bracket.fact (1,5,7) true)]

def tracermmmmmmpmp : List SignStep :=
  [.outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 3 8 true) ⟨(0,2,6),[],8,(Bracket.fact (2,6,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,5),[],7,(Bracket.fact (4,5,7) true)⟩,
   .outside (.support 2 7 true) ⟨(1,5,9),[],7,(Bracket.fact (5,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(2,6,7),[],8,(Bracket.fact (6,7,8) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(3,6,8),[],0,(Bracket.fact (3,6,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,6,8),[],9,(Bracket.fact (6,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) true)⟩,
   .outside (.support 2 7 true) ⟨(4,5,8),[],7,(Bracket.fact (5,8,7) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],0,(Bracket.fact (6,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(6,7,8),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨1,0,5,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,0,7) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true)]

def tablermmmmmmpmp : List SFact := signConclusions (initial ++ pathrmmmmmmpmp) tracermmmmmmpmp

theorem replayrmmmmmmpmp : replaySigns (initial ++ pathrmmmmmmpmp) tracermmmmmmpmp = some tablermmmmmmpmp := by decide +kernel

def pathrmmmmmmppmm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) true), (Bracket.fact (1,5,7) false), (Bracket.fact (1,6,7) false)]

def tracermmmmmmppmm : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 2 7 true) ⟨(0,1,6),[],7,(Bracket.fact (6,0,7) true)⟩,
   .outside (.support 3 8 true) ⟨(0,1,6),[],8,(Bracket.fact (1,6,8) true)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(1,6,9),[],8,(Bracket.fact (6,9,8) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],0,(Bracket.fact (6,9,0) true)⟩,
   .outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,7,8) true)]

def tablermmmmmmppmm : List SFact := signConclusions (initial ++ pathrmmmmmmppmm) tracermmmmmmppmm

theorem replayrmmmmmmppmm : replaySigns (initial ++ pathrmmmmmmppmm) tracermmmmmmppmm = some tablermmmmmmppmm := by decide +kernel

def pathrmmmmmmppmpmm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) true), (Bracket.fact (1,5,7) false), (Bracket.fact (1,6,7) true), (Bracket.fact (2,5,8) false), (Bracket.fact (2,6,9) false)]

def tracermmmmmmppmpmm : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 3 8 true) ⟨(0,1,6),[],8,(Bracket.fact (1,6,8) true)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,6),[],7,(Bracket.fact (4,6,7) true)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,8),[],7,(Bracket.fact (6,8,7) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,9),[],7,(Bracket.fact (6,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(1,6,9),[],8,(Bracket.fact (6,9,8) false)⟩,
   .outside (.support 3 8 true) ⟨(2,5,7),[],8,(Bracket.fact (5,7,8) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],0,(Bracket.fact (6,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],2,(Bracket.fact (4,6,2) true)⟩,
   .outside (.support 0 2 true) ⟨(5,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 0 2 true) ⟨(6,8,9),[],2,(Bracket.fact (6,8,2) false)⟩,
   .outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false)]

def tablermmmmmmppmpmm : List SFact := signConclusions (initial ++ pathrmmmmmmppmpmm) tracermmmmmmppmpmm

theorem replayrmmmmmmppmpmm : replaySigns (initial ++ pathrmmmmmmppmpmm) tracermmmmmmppmpmm = some tablermmmmmmppmpmm := by decide +kernel

def pathrmmmmmmppmpmpm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) true), (Bracket.fact (1,5,7) false), (Bracket.fact (1,6,7) true), (Bracket.fact (2,5,8) false), (Bracket.fact (2,6,9) true), (Bracket.fact (4,5,7) false)]

def tracermmmmmmppmpmpm : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 3 8 true) ⟨(0,1,6),[],8,(Bracket.fact (1,6,8) true)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 4 9 true) ⟨(0,2,6),[],9,(Bracket.fact (6,0,9) false)⟩,
   .outside (.support 3 8 true) ⟨(0,6,9),[],8,(Bracket.fact (6,9,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,6),[],7,(Bracket.fact (4,6,7) true)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,8),[],7,(Bracket.fact (6,8,7) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,9),[],7,(Bracket.fact (6,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(2,5,7),[],8,(Bracket.fact (5,7,8) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 2 7 true) ⟨(4,5,9),[],7,(Bracket.fact (5,9,7) true)⟩,
   .outside (.support 0 2 true) ⟨(5,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 8 4 true) ⟨(5,6,7),[],4,(Bracket.fact (5,6,4) false)⟩,
   .outside (.support 4 9 true) ⟨(5,6,7),[],9,(Bracket.fact (5,6,9) false)⟩,
   .outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false)]

def tablermmmmmmppmpmpm : List SFact := signConclusions (initial ++ pathrmmmmmmppmpmpm) tracermmmmmmppmpmpm

theorem replayrmmmmmmppmpmpm : replaySigns (initial ++ pathrmmmmmmppmpmpm) tracermmmmmmppmpmpm = some tablermmmmmmppmpmpm := by decide +kernel

def pathrmmmmmmppmpmppm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) true), (Bracket.fact (1,5,7) false), (Bracket.fact (1,6,7) true), (Bracket.fact (2,5,8) false), (Bracket.fact (2,6,9) true), (Bracket.fact (4,5,7) true), (Bracket.fact (5,7,9) false)]

def tracermmmmmmppmpmppm : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 3 8 true) ⟨(0,1,6),[],8,(Bracket.fact (1,6,8) true)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 4 9 true) ⟨(0,2,6),[],9,(Bracket.fact (6,0,9) false)⟩,
   .outside (.support 4 9 true) ⟨(0,5,7),[],9,(Bracket.fact (0,5,9) true)⟩,
   .outside (.support 7 3 true) ⟨(0,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(0,6,9),[],8,(Bracket.fact (6,9,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,6),[],7,(Bracket.fact (4,6,7) true)⟩,
   .outside (.support 2 7 true) ⟨(1,6,8),[],7,(Bracket.fact (6,8,7) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,9),[],7,(Bracket.fact (6,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(2,5,7),[],8,(Bracket.fact (5,7,8) true)⟩,
   .outside (.support 4 9 true) ⟨(2,5,7),[],9,(Bracket.fact (2,5,9) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(5,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 4 9 true) ⟨(5,6,7),[],9,(Bracket.fact (5,6,9) false)⟩,
   .outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false)]

def tablermmmmmmppmpmppm : List SFact := signConclusions (initial ++ pathrmmmmmmppmpmppm) tracermmmmmmppmpmppm

theorem replayrmmmmmmppmpmppm : replaySigns (initial ++ pathrmmmmmmppmpmppm) tracermmmmmmppmpmppm = some tablermmmmmmppmpmppm := by decide +kernel

def pathrmmmmmmppmpmppp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) true), (Bracket.fact (1,5,7) false), (Bracket.fact (1,6,7) true), (Bracket.fact (2,5,8) false), (Bracket.fact (2,6,9) true), (Bracket.fact (4,5,7) true), (Bracket.fact (5,7,9) true)]

def tracermmmmmmppmpmppp : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 3 8 true) ⟨(0,1,6),[],8,(Bracket.fact (1,6,8) true)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 4 9 true) ⟨(0,2,6),[],9,(Bracket.fact (6,0,9) false)⟩,
   .outside (.support 3 8 true) ⟨(0,6,9),[],8,(Bracket.fact (6,9,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,6),[],7,(Bracket.fact (4,6,7) true)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,8),[],7,(Bracket.fact (6,8,7) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,9),[],7,(Bracket.fact (6,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(2,5,7),[],8,(Bracket.fact (5,7,8) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 0 2 true) ⟨(5,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false)]

def tablermmmmmmppmpmppp : List SFact := signConclusions (initial ++ pathrmmmmmmppmpmppp) tracermmmmmmppmpmppp

theorem replayrmmmmmmppmpmppp : replaySigns (initial ++ pathrmmmmmmppmpmppp) tracermmmmmmppmpmppp = some tablermmmmmmppmpmppp := by decide +kernel

def pathrmmmmmmppmppmmm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) true), (Bracket.fact (1,5,7) false), (Bracket.fact (1,6,7) true), (Bracket.fact (2,5,8) true), (Bracket.fact (2,6,9) false), (Bracket.fact (4,5,7) false), (Bracket.fact (5,7,8) false)]

def tracermmmmmmppmppmmm : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 3 8 true) ⟨(0,1,6),[],8,(Bracket.fact (1,6,8) true)⟩,
   .outside (.support 3 8 true) ⟨(0,2,5),[],8,(Bracket.fact (5,0,8) false)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 3 8 true) ⟨(1,2,5),[],8,(Bracket.fact (5,1,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,6),[],7,(Bracket.fact (4,6,7) true)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(1,5,9),[],8,(Bracket.fact (5,9,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,8),[],7,(Bracket.fact (6,8,7) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,9),[],7,(Bracket.fact (6,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(1,6,9),[],8,(Bracket.fact (6,9,8) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 2 7 true) ⟨(4,5,9),[],7,(Bracket.fact (5,9,7) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],0,(Bracket.fact (6,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],2,(Bracket.fact (4,6,2) true)⟩,
   .outside (.support 0 2 true) ⟨(5,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 3 8 true) ⟨(5,6,7),[],8,(Bracket.fact (5,6,8) false)⟩,
   .outside (.support 8 4 true) ⟨(5,6,7),[],4,(Bracket.fact (5,6,4) false)⟩,
   .outside (.support 4 9 true) ⟨(5,6,7),[],9,(Bracket.fact (5,6,9) false)⟩,
   .outside (.support 0 2 true) ⟨(5,6,9),[],2,(Bracket.fact (5,6,2) true)⟩,
   .outside (.support 0 2 true) ⟨(6,8,9),[],2,(Bracket.fact (6,8,2) false)⟩,
   .outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false)]

def tablermmmmmmppmppmmm : List SFact := signConclusions (initial ++ pathrmmmmmmppmppmmm) tracermmmmmmppmppmmm

theorem replayrmmmmmmppmppmmm : replaySigns (initial ++ pathrmmmmmmppmppmmm) tracermmmmmmppmppmmm = some tablermmmmmmppmppmmm := by decide +kernel

def pathrmmmmmmppmppmmp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) true), (Bracket.fact (1,5,7) false), (Bracket.fact (1,6,7) true), (Bracket.fact (2,5,8) true), (Bracket.fact (2,6,9) false), (Bracket.fact (4,5,7) false), (Bracket.fact (5,7,8) true)]

def tracermmmmmmppmppmmp : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 3 8 true) ⟨(0,1,6),[],8,(Bracket.fact (1,6,8) true)⟩,
   .outside (.support 3 8 true) ⟨(0,2,5),[],8,(Bracket.fact (5,0,8) false)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 3 8 true) ⟨(1,2,5),[],8,(Bracket.fact (5,1,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,6),[],7,(Bracket.fact (4,6,7) true)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(1,5,9),[],8,(Bracket.fact (5,9,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,8),[],7,(Bracket.fact (6,8,7) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,9),[],7,(Bracket.fact (6,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(1,6,9),[],8,(Bracket.fact (6,9,8) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 2 7 true) ⟨(4,5,9),[],7,(Bracket.fact (5,9,7) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],0,(Bracket.fact (6,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],2,(Bracket.fact (4,6,2) true)⟩,
   .outside (.support 0 2 true) ⟨(5,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 8 4 true) ⟨(5,6,7),[],4,(Bracket.fact (5,6,4) false)⟩,
   .outside (.support 4 9 true) ⟨(5,6,7),[],9,(Bracket.fact (5,6,9) false)⟩,
   .outside (.support 0 2 true) ⟨(5,6,9),[],2,(Bracket.fact (5,6,2) true)⟩,
   .outside (.support 0 2 true) ⟨(6,8,9),[],2,(Bracket.fact (6,8,2) false)⟩,
   .outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false)]

def tablermmmmmmppmppmmp : List SFact := signConclusions (initial ++ pathrmmmmmmppmppmmp) tracermmmmmmppmppmmp

theorem replayrmmmmmmppmppmmp : replaySigns (initial ++ pathrmmmmmmppmppmmp) tracermmmmmmppmppmmp = some tablermmmmmmppmppmmp := by decide +kernel

def pathrmmmmmmppmppmpm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) true), (Bracket.fact (1,5,7) false), (Bracket.fact (1,6,7) true), (Bracket.fact (2,5,8) true), (Bracket.fact (2,6,9) false), (Bracket.fact (4,5,7) true), (Bracket.fact (5,7,9) false)]

def tracermmmmmmppmppmpm : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 3 8 true) ⟨(0,1,6),[],8,(Bracket.fact (1,6,8) true)⟩,
   .outside (.support 3 8 true) ⟨(0,2,5),[],8,(Bracket.fact (5,0,8) false)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 4 9 true) ⟨(0,5,7),[],9,(Bracket.fact (0,5,9) true)⟩,
   .outside (.support 7 3 true) ⟨(0,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(0,5,9),[],8,(Bracket.fact (5,9,8) false)⟩,
   .outside (.support 3 8 true) ⟨(1,2,5),[],8,(Bracket.fact (5,1,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,6),[],7,(Bracket.fact (4,6,7) true)⟩,
   .outside (.support 2 7 true) ⟨(1,6,8),[],7,(Bracket.fact (6,8,7) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,9),[],7,(Bracket.fact (6,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(1,6,9),[],8,(Bracket.fact (6,9,8) false)⟩,
   .outside (.support 4 9 true) ⟨(2,5,7),[],9,(Bracket.fact (2,5,9) true)⟩,
   .outside (.support 2 7 true) ⟨(4,5,8),[],7,(Bracket.fact (5,8,7) false)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],0,(Bracket.fact (6,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],2,(Bracket.fact (4,6,2) true)⟩,
   .outside (.support 0 2 true) ⟨(5,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 4 9 true) ⟨(5,6,7),[],9,(Bracket.fact (5,6,9) false)⟩,
   .outside (.support 0 2 true) ⟨(5,6,9),[],2,(Bracket.fact (5,6,2) true)⟩,
   .outside (.support 0 2 true) ⟨(6,8,9),[],2,(Bracket.fact (6,8,2) false)⟩,
   .outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false)]

def tablermmmmmmppmppmpm : List SFact := signConclusions (initial ++ pathrmmmmmmppmppmpm) tracermmmmmmppmppmpm

theorem replayrmmmmmmppmppmpm : replaySigns (initial ++ pathrmmmmmmppmppmpm) tracermmmmmmppmppmpm = some tablermmmmmmppmppmpm := by decide +kernel

def pathrmmmmmmppmppmpp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) true), (Bracket.fact (1,5,7) false), (Bracket.fact (1,6,7) true), (Bracket.fact (2,5,8) true), (Bracket.fact (2,6,9) false), (Bracket.fact (4,5,7) true), (Bracket.fact (5,7,9) true)]

def tracermmmmmmppmppmpp : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 3 8 true) ⟨(0,1,6),[],8,(Bracket.fact (1,6,8) true)⟩,
   .outside (.support 3 8 true) ⟨(0,2,5),[],8,(Bracket.fact (5,0,8) false)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 3 8 true) ⟨(1,2,5),[],8,(Bracket.fact (5,1,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,6),[],7,(Bracket.fact (4,6,7) true)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(1,5,9),[],8,(Bracket.fact (5,9,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,8),[],7,(Bracket.fact (6,8,7) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,9),[],7,(Bracket.fact (6,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(1,6,9),[],8,(Bracket.fact (6,9,8) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 2 7 true) ⟨(4,5,8),[],7,(Bracket.fact (5,8,7) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],0,(Bracket.fact (6,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],2,(Bracket.fact (4,6,2) true)⟩,
   .outside (.support 0 2 true) ⟨(5,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 0 2 true) ⟨(6,8,9),[],2,(Bracket.fact (6,8,2) false)⟩,
   .outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false)]

def tablermmmmmmppmppmpp : List SFact := signConclusions (initial ++ pathrmmmmmmppmppmpp) tracermmmmmmppmppmpp

theorem replayrmmmmmmppmppmpp : replaySigns (initial ++ pathrmmmmmmppmppmpp) tracermmmmmmppmppmpp = some tablermmmmmmppmppmpp := by decide +kernel

def pathrmmmmmmppmpppm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) true), (Bracket.fact (1,5,7) false), (Bracket.fact (1,6,7) true), (Bracket.fact (2,5,8) true), (Bracket.fact (2,6,9) true), (Bracket.fact (4,5,7) false)]

def tracermmmmmmppmpppm : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 3 8 true) ⟨(0,1,6),[],8,(Bracket.fact (1,6,8) true)⟩,
   .outside (.support 3 8 true) ⟨(0,2,5),[],8,(Bracket.fact (5,0,8) false)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 4 9 true) ⟨(0,2,6),[],9,(Bracket.fact (6,0,9) false)⟩,
   .outside (.support 3 8 true) ⟨(0,6,9),[],8,(Bracket.fact (6,9,8) false)⟩,
   .outside (.support 3 8 true) ⟨(1,2,5),[],8,(Bracket.fact (5,1,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,6),[],7,(Bracket.fact (4,6,7) true)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(1,5,9),[],8,(Bracket.fact (5,9,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,8),[],7,(Bracket.fact (6,8,7) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,9),[],7,(Bracket.fact (6,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 2 7 true) ⟨(4,5,9),[],7,(Bracket.fact (5,9,7) true)⟩,
   .outside (.support 0 2 true) ⟨(5,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 8 4 true) ⟨(5,6,7),[],4,(Bracket.fact (5,6,4) false)⟩,
   .outside (.support 4 9 true) ⟨(5,6,7),[],9,(Bracket.fact (5,6,9) false)⟩,
   .outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .outside (.capacity [5] true (89947/157000) .box) ⟨(2,3,8),[],6,(Bracket.fact (8,2,6) false)⟩,
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false)]

def tablermmmmmmppmpppm : List SFact := signConclusions (initial ++ pathrmmmmmmppmpppm) tracermmmmmmppmpppm

theorem replayrmmmmmmppmpppm : replaySigns (initial ++ pathrmmmmmmppmpppm) tracermmmmmmppmpppm = some tablermmmmmmppmpppm := by decide +kernel

def pathrmmmmmmppmppppm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) true), (Bracket.fact (1,5,7) false), (Bracket.fact (1,6,7) true), (Bracket.fact (2,5,8) true), (Bracket.fact (2,6,9) true), (Bracket.fact (4,5,7) true), (Bracket.fact (5,7,9) false)]

def tracermmmmmmppmppppm : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 3 8 true) ⟨(0,1,6),[],8,(Bracket.fact (1,6,8) true)⟩,
   .outside (.support 3 8 true) ⟨(0,2,5),[],8,(Bracket.fact (5,0,8) false)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 4 9 true) ⟨(0,2,6),[],9,(Bracket.fact (6,0,9) false)⟩,
   .outside (.support 4 9 true) ⟨(0,5,7),[],9,(Bracket.fact (0,5,9) true)⟩,
   .outside (.support 7 3 true) ⟨(0,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(0,5,9),[],8,(Bracket.fact (5,9,8) false)⟩,
   .outside (.support 3 8 true) ⟨(0,6,9),[],8,(Bracket.fact (6,9,8) false)⟩,
   .outside (.support 3 8 true) ⟨(1,2,5),[],8,(Bracket.fact (5,1,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,6),[],7,(Bracket.fact (4,6,7) true)⟩,
   .outside (.support 2 7 true) ⟨(1,6,8),[],7,(Bracket.fact (6,8,7) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,9),[],7,(Bracket.fact (6,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 4 9 true) ⟨(2,5,7),[],9,(Bracket.fact (2,5,9) true)⟩,
   .outside (.support 2 7 true) ⟨(4,5,8),[],7,(Bracket.fact (5,8,7) false)⟩,
   .outside (.support 0 2 true) ⟨(5,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 4 9 true) ⟨(5,6,7),[],9,(Bracket.fact (5,6,9) false)⟩,
   .outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .outside (.capacity [5] true (89947/157000) .box) ⟨(2,3,8),[],6,(Bracket.fact (8,2,6) false)⟩,
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false)]

def tablermmmmmmppmppppm : List SFact := signConclusions (initial ++ pathrmmmmmmppmppppm) tracermmmmmmppmppppm

theorem replayrmmmmmmppmppppm : replaySigns (initial ++ pathrmmmmmmppmppppm) tracermmmmmmppmppppm = some tablermmmmmmppmppppm := by decide +kernel

def pathrmmmmmmppmppppp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) true), (Bracket.fact (1,5,7) false), (Bracket.fact (1,6,7) true), (Bracket.fact (2,5,8) true), (Bracket.fact (2,6,9) true), (Bracket.fact (4,5,7) true), (Bracket.fact (5,7,9) true)]

def tracermmmmmmppmppppp : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 3 8 true) ⟨(0,1,6),[],8,(Bracket.fact (1,6,8) true)⟩,
   .outside (.support 3 8 true) ⟨(0,2,5),[],8,(Bracket.fact (5,0,8) false)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 4 9 true) ⟨(0,2,6),[],9,(Bracket.fact (6,0,9) false)⟩,
   .outside (.support 3 8 true) ⟨(0,6,9),[],8,(Bracket.fact (6,9,8) false)⟩,
   .outside (.support 3 8 true) ⟨(1,2,5),[],8,(Bracket.fact (5,1,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,6),[],7,(Bracket.fact (4,6,7) true)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(1,5,9),[],8,(Bracket.fact (5,9,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,8),[],7,(Bracket.fact (6,8,7) false)⟩,
   .outside (.support 2 7 true) ⟨(1,6,9),[],7,(Bracket.fact (6,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 2 7 true) ⟨(4,5,8),[],7,(Bracket.fact (5,8,7) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 0 2 true) ⟨(5,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .outside (.capacity [5] true (89947/157000) .box) ⟨(2,3,8),[],6,(Bracket.fact (8,2,6) false)⟩,
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false)]

def tablermmmmmmppmppppp : List SFact := signConclusions (initial ++ pathrmmmmmmppmppppp) tracermmmmmmppmppppp

theorem replayrmmmmmmppmppppp : replaySigns (initial ++ pathrmmmmmmppmppppp) tracermmmmmmppmppppp = some tablermmmmmmppmppppp := by decide +kernel

def pathrmmmmmmppp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) false), (Bracket.fact (7,5,6) true), (Bracket.fact (0,6,8) true), (Bracket.fact (1,5,7) true)]

def tracermmmmmmppp : List SignStep :=
  [.outside (.support 3 8 true) ⟨(0,1,6),[],8,(Bracket.fact (1,6,8) true)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,5),[],7,(Bracket.fact (4,5,7) true)⟩,
   .outside (.support 2 7 true) ⟨(1,5,9),[],7,(Bracket.fact (5,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(1,6,9),[],8,(Bracket.fact (6,9,8) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 2 7 true) ⟨(4,5,8),[],7,(Bracket.fact (5,8,7) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],0,(Bracket.fact (6,9,0) true)⟩,
   .outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨1,0,5,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,0,7) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true)]

def tablermmmmmmppp : List SFact := signConclusions (initial ++ pathrmmmmmmppp) tracermmmmmmppp

theorem replayrmmmmmmppp : replaySigns (initial ++ pathrmmmmmmppp) tracermmmmmmppp = some tablermmmmmmppp := by decide +kernel

def pathrmmmmmpmmm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) true), (Bracket.fact (7,5,6) false), (Bracket.fact (9,5,6) false), (Bracket.fact (0,5,7) false)]

def tracermmmmmpmmm : List SignStep :=
  [.outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,6,8),[],9,(Bracket.fact (6,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],0,(Bracket.fact (6,9,0) true)⟩,
   .outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,4,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,6,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,5,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) true)]

def tablermmmmmpmmm : List SFact := signConclusions (initial ++ pathrmmmmmpmmm) tracermmmmmpmmm

theorem replayrmmmmmpmmm : replaySigns (initial ++ pathrmmmmmpmmm) tracermmmmmpmmm = some tablermmmmmpmmm := by decide +kernel

def pathrmmmmmpmmp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) true), (Bracket.fact (7,5,6) false), (Bracket.fact (9,5,6) false), (Bracket.fact (0,5,7) true)]

def tracermmmmmpmmp : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (1,5,7) true)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 2 7 true) ⟨(0,4,5),[],7,(Bracket.fact (4,5,7) true)⟩,
   .outside (.support 2 7 true) ⟨(1,5,9),[],7,(Bracket.fact (5,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,6,8),[],9,(Bracket.fact (6,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) true)⟩,
   .outside (.support 2 7 true) ⟨(4,5,8),[],7,(Bracket.fact (5,8,7) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],0,(Bracket.fact (6,9,0) true)⟩,
   .outside (.support 4 9 true) ⟨(5,6,7),[],9,(Bracket.fact (6,7,9) true)⟩,
   .outside (.support 2 7 true) ⟨(6,8,9),[],7,(Bracket.fact (6,8,7) false)⟩,
   .outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (21/50) .sidePair) ⟨(0,2,7),[],6,(Bracket.fact (7,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,6,8) false)]

def tablermmmmmpmmp : List SFact := signConclusions (initial ++ pathrmmmmmpmmp) tracermmmmmpmmp

theorem replayrmmmmmpmmp : replaySigns (initial ++ pathrmmmmmpmmp) tracermmmmmpmmp = some tablermmmmmpmmp := by decide +kernel

def pathrmmmmmpmpm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) true), (Bracket.fact (7,5,6) false), (Bracket.fact (9,5,6) true), (Bracket.fact (0,5,7) false)]

def tracermmmmmpmpm : List SignStep :=
  [.outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,6,8),[],9,(Bracket.fact (6,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],0,(Bracket.fact (6,9,0) true)⟩,
   .outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,4,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,2,9) false),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) true)]

def tablermmmmmpmpm : List SFact := signConclusions (initial ++ pathrmmmmmpmpm) tracermmmmmpmpm

theorem replayrmmmmmpmpm : replaySigns (initial ++ pathrmmmmmpmpm) tracermmmmmpmpm = some tablermmmmmpmpm := by decide +kernel

def pathrmmmmmpmpp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) true), (Bracket.fact (7,5,6) false), (Bracket.fact (9,5,6) true), (Bracket.fact (0,5,7) true)]

def tracermmmmmpmpp : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (1,5,7) true)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 2 7 true) ⟨(0,4,5),[],7,(Bracket.fact (4,5,7) true)⟩,
   .outside (.support 2 7 true) ⟨(1,5,9),[],7,(Bracket.fact (5,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,6,8),[],9,(Bracket.fact (6,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) true)⟩,
   .outside (.support 2 7 true) ⟨(4,5,8),[],7,(Bracket.fact (5,8,7) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],0,(Bracket.fact (6,9,0) true)⟩,
   .outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (21/50) .sidePair) ⟨(0,2,7),[],6,(Bracket.fact (7,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,2,9) false),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) true)]

def tablermmmmmpmpp : List SFact := signConclusions (initial ++ pathrmmmmmpmpp) tracermmmmmpmpp

theorem replayrmmmmmpmpp : replaySigns (initial ++ pathrmmmmmpmpp) tracermmmmmpmpp = some tablermmmmmpmpp := by decide +kernel

def pathrmmmmmpp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) false), (Bracket.fact (1,5,6) true), (Bracket.fact (7,5,6) true)]

def tracermmmmmpp : List SignStep :=
  [.outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,6,8),[],9,(Bracket.fact (6,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],0,(Bracket.fact (6,9,0) true)⟩,
   .outside (.capacity [5] true (2133/3125) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,0,7) true),
   .plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,1,2,6,7⟩ (Bracket.fact (5,1,7) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,1,7) true),
   .plucker ⟨6,1,2,7,8⟩ (Bracket.fact (6,7,8) true)]

def tablermmmmmpp : List SFact := signConclusions (initial ++ pathrmmmmmpp) tracermmmmmpp

theorem replayrmmmmmpp : replaySigns (initial ++ pathrmmmmmpp) tracermmmmmpp = some tablermmmmmpp := by decide +kernel

def pathrmmmmp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) false), (Bracket.fact (0,4,6) true)]

def tracermmmmp : List SignStep :=
  [.outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 8 4 true) ⟨(0,2,6),[],4,(Bracket.fact (2,6,4) false)⟩,
   .outside (.support 8 4 true) ⟨(0,5,6),[],4,(Bracket.fact (5,6,4) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 8 4 true) ⟨(2,6,7),[],4,(Bracket.fact (6,7,4) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,6),[],0,(Bracket.fact (6,3,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(3,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 4 9 true) ⟨(3,6,8),[],9,(Bracket.fact (6,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,6),[],2,(Bracket.fact (5,6,2) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,8),[],0,(Bracket.fact (6,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(4,6,8),[],2,(Bracket.fact (6,8,2) false)⟩,
   .outside (.support 2 7 true) ⟨(4,6,8),[],7,(Bracket.fact (6,8,7) false)⟩,
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,6,8) false)]

def tablermmmmp : List SFact := signConclusions (initial ++ pathrmmmmp) tracermmmmp

theorem replayrmmmmp : replaySigns (initial ++ pathrmmmmp) tracermmmmp = some tablermmmmp := by decide +kernel

def pathrmmmp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) false), (Bracket.fact (0,3,5) true)]

def tracermmmp : List SignStep :=
  [.outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 7 3 true) ⟨(1,6,9),[],3,(Bracket.fact (6,9,3) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,7),[],0,(Bracket.fact (5,7,0) false)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 4 9 true) ⟨(3,6,8),[],9,(Bracket.fact (6,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨4,1,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) true)]

def tablermmmp : List SFact := signConclusions (initial ++ pathrmmmp) tracermmmp

theorem replayrmmmp : replaySigns (initial ++ pathrmmmp) tracermmmp = some tablermmmp := by decide +kernel

def pathrmmpmmm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) true), (Bracket.fact (2,5,8) false), (Bracket.fact (5,6,7) false), (Bracket.fact (1,5,7) false)]

def tracermmpmmm : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 7 3 true) ⟨(0,1,6),[],3,(Bracket.fact (6,0,3) true)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(2,5,7),[],8,(Bracket.fact (5,7,8) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 9 1 true) ⟨(3,6,7),[],1,(Bracket.fact (6,7,1) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨1,0,3,5,6⟩ (Bracket.fact (1,5,6) true),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,1,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨5,1,2,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) true)]

def tablermmpmmm : List SFact := signConclusions (initial ++ pathrmmpmmm) tracermmpmmm

theorem replayrmmpmmm : replaySigns (initial ++ pathrmmpmmm) tracermmpmmm = some tablermmpmmm := by decide +kernel

def pathrmmpmmp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) true), (Bracket.fact (2,5,8) false), (Bracket.fact (5,6,7) false), (Bracket.fact (1,5,7) true)]

def tracermmpmmp : List SignStep :=
  [.outside (.support 7 3 true) ⟨(0,1,6),[],3,(Bracket.fact (6,0,3) true)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,5),[],7,(Bracket.fact (4,5,7) true)⟩,
   .outside (.support 2 7 true) ⟨(1,5,9),[],7,(Bracket.fact (5,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(2,5,7),[],8,(Bracket.fact (5,7,8) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 9 1 true) ⟨(3,6,7),[],1,(Bracket.fact (6,7,1) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.support 9 1 true) ⟨(5,6,7),[],1,(Bracket.fact (5,6,1) true)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,1,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,1,2,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) true)]

def tablermmpmmp : List SFact := signConclusions (initial ++ pathrmmpmmp) tracermmpmmp

theorem replayrmmpmmp : replaySigns (initial ++ pathrmmpmmp) tracermmpmmp = some tablermmpmmp := by decide +kernel

def pathrmmpmpm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) true), (Bracket.fact (2,5,8) false), (Bracket.fact (5,6,7) true), (Bracket.fact (1,6,8) false)]

def tracermmpmpm : List SignStep :=
  [.outside (.support 7 3 true) ⟨(0,1,6),[],3,(Bracket.fact (6,0,3) true)⟩,
   .outside (.support 3 8 true) ⟨(0,1,6),[],8,(Bracket.fact (6,0,8) true)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 3 8 true) ⟨(0,2,6),[],8,(Bracket.fact (2,6,8) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(2,5,7),[],8,(Bracket.fact (5,7,8) true)⟩,
   .outside (.support 3 8 true) ⟨(2,6,7),[],8,(Bracket.fact (6,7,8) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 9 1 true) ⟨(3,6,7),[],1,(Bracket.fact (6,7,1) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨1,0,3,5,6⟩ (Bracket.fact (1,5,6) true),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,1,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,0,7) true),
   .plucker ⟨5,1,2,6,7⟩ (Bracket.fact (5,1,7) true),
   .plucker ⟨5,1,2,6,8⟩ (Bracket.fact (5,6,8) false)]

def tablermmpmpm : List SFact := signConclusions (initial ++ pathrmmpmpm) tracermmpmpm

theorem replayrmmpmpm : replaySigns (initial ++ pathrmmpmpm) tracermmpmpm = some tablermmpmpm := by decide +kernel

def pathrmmpmpp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) true), (Bracket.fact (2,5,8) false), (Bracket.fact (5,6,7) true), (Bracket.fact (1,6,8) true)]

def tracermmpmpp : List SignStep :=
  [.outside (.support 7 3 true) ⟨(0,1,6),[],3,(Bracket.fact (6,0,3) true)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(1,6,9),[],8,(Bracket.fact (6,9,8) false)⟩,
   .outside (.support 3 8 true) ⟨(2,5,7),[],8,(Bracket.fact (5,7,8) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 9 1 true) ⟨(3,6,7),[],1,(Bracket.fact (6,7,1) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .plucker ⟨1,0,3,5,6⟩ (Bracket.fact (1,5,6) true),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,6,8) false),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,1,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,0,7) true),
   .plucker ⟨5,1,2,6,7⟩ (Bracket.fact (5,1,7) true),
   .plucker ⟨5,1,2,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,1,2,7,8⟩ (Bracket.fact (6,7,8) true)]

def tablermmpmpp : List SFact := signConclusions (initial ++ pathrmmpmpp) tracermmpmpp

theorem replayrmmpmpp : replaySigns (initial ++ pathrmmpmpp) tracermmpmpp = some tablermmpmpp := by decide +kernel

def pathrmmppm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) true), (Bracket.fact (2,5,8) true), (Bracket.fact (5,6,7) false)]

def tracermmppm : List SignStep :=
  [.outside (.support 7 3 true) ⟨(0,1,6),[],3,(Bracket.fact (6,0,3) true)⟩,
   .outside (.support 3 8 true) ⟨(0,2,5),[],8,(Bracket.fact (5,0,8) false)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 3 8 true) ⟨(1,2,5),[],8,(Bracket.fact (5,1,8) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(1,5,9),[],8,(Bracket.fact (5,9,8) false)⟩,
   .outside (.support 0 2 true) ⟨(3,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 9 1 true) ⟨(3,6,7),[],1,(Bracket.fact (6,7,1) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .outside (.capacity [5] true (89947/157000) .box) ⟨(2,3,8),[],6,(Bracket.fact (8,2,6) false)⟩,
   .plucker ⟨1,0,3,5,6⟩ (Bracket.fact (1,5,6) true),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,1,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,2,4,6,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨5,2,4,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) true)]

def tablermmppm : List SFact := signConclusions (initial ++ pathrmmppm) tracermmppm

theorem replayrmmppm : replaySigns (initial ++ pathrmmppm) tracermmppm = some tablermmppm := by decide +kernel

def pathrmmppp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) false), (Bracket.fact (1,3,6) true), (Bracket.fact (2,5,8) true), (Bracket.fact (5,6,7) true)]

def tracermmppp : List SignStep :=
  [.outside (.support 7 3 true) ⟨(0,1,6),[],3,(Bracket.fact (6,0,3) true)⟩,
   .outside (.support 3 8 true) ⟨(0,2,5),[],8,(Bracket.fact (5,0,8) false)⟩,
   .outside (.support 8 4 true) ⟨(0,2,5),[],4,(Bracket.fact (5,0,4) false)⟩,
   .outside (.support 3 8 true) ⟨(1,2,5),[],8,(Bracket.fact (5,1,8) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(1,5,9),[],8,(Bracket.fact (5,9,8) false)⟩,
   .outside (.support 0 2 true) ⟨(3,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 9 1 true) ⟨(3,6,7),[],1,(Bracket.fact (6,7,1) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .outside (.capacity [5] true (89947/157000) .box) ⟨(2,3,8),[],6,(Bracket.fact (8,2,6) false)⟩,
   .plucker ⟨1,0,3,5,6⟩ (Bracket.fact (1,5,6) true),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨4,1,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,0,7) true),
   .plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,1,2,6,7⟩ (Bracket.fact (5,1,7) true),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) true)]

def tablermmppp : List SFact := signConclusions (initial ++ pathrmmppp) tracermmppp

theorem replayrmmppp : replaySigns (initial ++ pathrmmppp) tracermmppp = some tablermmppp := by decide +kernel

def pathrmpmmm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) true), (Bracket.fact (5,6,7) false), (Bracket.fact (0,5,8) false), (Bracket.fact (0,4,6) false)]

def tracermpmmm : List SignStep :=
  [.outside (.support 3 8 true) ⟨(0,2,5),[],8,(Bracket.fact (2,5,8) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(2,5,7),[],8,(Bracket.fact (5,7,8) true)⟩,
   .outside (.support 8 4 true) ⟨(2,5,7),[],4,(Bracket.fact (5,7,4) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (3,5,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(4,6,9),[],0,(Bracket.fact (6,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(5,7,8),[],0,(Bracket.fact (5,7,0) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,4,5,6⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true)]

def tablermpmmm : List SFact := signConclusions (initial ++ pathrmpmmm) tracermpmmm

theorem replayrmpmmm : replaySigns (initial ++ pathrmpmmm) tracermpmmm = some tablermpmmm := by decide +kernel

def pathrmpmmp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) true), (Bracket.fact (5,6,7) false), (Bracket.fact (0,5,8) false), (Bracket.fact (0,4,6) true)]

def tracermpmmp : List SignStep :=
  [.outside (.support 3 8 true) ⟨(0,2,5),[],8,(Bracket.fact (2,5,8) false)⟩,
   .outside (.support 8 4 true) ⟨(0,2,6),[],4,(Bracket.fact (2,6,4) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(2,5,7),[],8,(Bracket.fact (5,7,8) true)⟩,
   .outside (.support 8 4 true) ⟨(2,5,7),[],4,(Bracket.fact (5,7,4) true)⟩,
   .outside (.support 8 4 true) ⟨(2,6,7),[],4,(Bracket.fact (6,7,4) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,6),[],0,(Bracket.fact (6,3,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (3,5,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,6,7),[],0,(Bracket.fact (6,7,0) false)⟩,
   .outside (.support 0 2 true) ⟨(4,6,8),[],0,(Bracket.fact (6,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(4,6,8),[],2,(Bracket.fact (6,8,2) false)⟩,
   .outside (.support 2 7 true) ⟨(4,6,8),[],7,(Bracket.fact (6,8,7) false)⟩,
   .outside (.support 0 2 true) ⟨(5,7,8),[],0,(Bracket.fact (5,7,0) false)⟩,
   .outside (.capacity [6] false (2133/3125) .box) ⟨(0,1,4),[],5,(Bracket.fact (4,0,5) true)⟩,
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,6,8) false)]

def tablermpmmp : List SFact := signConclusions (initial ++ pathrmpmmp) tracermpmmp

theorem replayrmpmmp : replaySigns (initial ++ pathrmpmmp) tracermpmmp = some tablermpmmp := by decide +kernel

def pathrmpmpm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) true), (Bracket.fact (5,6,7) false), (Bracket.fact (0,5,8) true), (Bracket.fact (2,5,9) false)]

def tracermpmpm : List SignStep :=
  [.outside (.support 3 8 true) ⟨(0,1,5),[],8,(Bracket.fact (1,5,8) true)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(1,5,9),[],8,(Bracket.fact (5,9,8) false)⟩,
   .outside (.support 8 4 true) ⟨(2,5,7),[],4,(Bracket.fact (5,7,4) true)⟩,
   .outside (.support 4 9 true) ⟨(2,5,7),[],9,(Bracket.fact (5,7,9) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,8),[],0,(Bracket.fact (4,5,0) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,8),[],2,(Bracket.fact (5,8,2) false)⟩,
   .outside (.support 2 7 true) ⟨(4,5,8),[],7,(Bracket.fact (5,8,7) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],0,(Bracket.fact (5,9,0) true)⟩]

def tablermpmpm : List SFact := signConclusions (initial ++ pathrmpmpm) tracermpmpm

theorem replayrmpmpm : replaySigns (initial ++ pathrmpmpm) tracermpmpm = some tablermpmpm := by decide +kernel

def pathrmpmppm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) true), (Bracket.fact (5,6,7) false), (Bracket.fact (0,5,8) true), (Bracket.fact (2,5,9) true), (Bracket.fact (5,6,9) false)]

def tracermpmppm : List SignStep :=
  [.outside (.support 3 8 true) ⟨(0,1,5),[],8,(Bracket.fact (1,5,8) true)⟩,
   .outside (.support 4 9 true) ⟨(0,2,5),[],9,(Bracket.fact (5,0,9) false)⟩,
   .outside (.support 3 8 true) ⟨(0,5,9),[],8,(Bracket.fact (5,9,8) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 8 4 true) ⟨(2,5,7),[],4,(Bracket.fact (5,7,4) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,8),[],0,(Bracket.fact (4,5,0) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,8),[],2,(Bracket.fact (5,8,2) false)⟩,
   .outside (.support 2 7 true) ⟨(4,5,8),[],7,(Bracket.fact (5,8,7) false)⟩,
   .plucker ⟨5,0,2,6,9⟩ (Bracket.fact (5,2,6) false),
   .plucker ⟨5,0,4,6,9⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,2,3,6,7⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,2,6,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,3,4,5,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨6,3,4,5,9⟩ (Bracket.fact (6,3,9) true),
   .plucker ⟨6,3,4,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,3,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,3,5,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,6) false),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,4,6) true)]

def tablermpmppm : List SFact := signConclusions (initial ++ pathrmpmppm) tracermpmppm

theorem replayrmpmppm : replaySigns (initial ++ pathrmpmppm) tracermpmppm = some tablermpmppm := by decide +kernel

def pathrmpmpppmm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) true), (Bracket.fact (5,6,7) false), (Bracket.fact (0,5,8) true), (Bracket.fact (2,5,9) true), (Bracket.fact (5,6,9) true), (Bracket.fact (1,5,7) false), (Bracket.fact (4,5,6) false)]

def tracermpmpppmm : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 3 8 true) ⟨(0,1,5),[],8,(Bracket.fact (1,5,8) true)⟩,
   .outside (.support 4 9 true) ⟨(0,2,5),[],9,(Bracket.fact (5,0,9) false)⟩,
   .outside (.support 4 9 true) ⟨(0,5,6),[],9,(Bracket.fact (6,0,9) false)⟩,
   .outside (.support 3 8 true) ⟨(0,5,9),[],8,(Bracket.fact (5,9,8) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 8 4 true) ⟨(2,5,7),[],4,(Bracket.fact (5,7,4) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,8),[],0,(Bracket.fact (4,5,0) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,8),[],2,(Bracket.fact (5,8,2) false)⟩,
   .outside (.support 2 7 true) ⟨(4,5,8),[],7,(Bracket.fact (5,8,7) false)⟩,
   .outside (.support 8 4 true) ⟨(5,6,7),[],4,(Bracket.fact (6,7,4) true)⟩,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨4,1,2,5,6⟩ (Bracket.fact (4,2,6) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,1,6) false),
   .plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,1,5,6⟩ (Bracket.fact (7,1,6) false),
   .plucker ⟨9,0,2,5,6⟩ (Bracket.fact (9,2,6) true)]

def tablermpmpppmm : List SFact := signConclusions (initial ++ pathrmpmpppmm) tracermpmpppmm

theorem replayrmpmpppmm : replaySigns (initial ++ pathrmpmpppmm) tracermpmpppmm = some tablermpmpppmm := by decide +kernel

def pathrmpmpppmp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) true), (Bracket.fact (5,6,7) false), (Bracket.fact (0,5,8) true), (Bracket.fact (2,5,9) true), (Bracket.fact (5,6,9) true), (Bracket.fact (1,5,7) false), (Bracket.fact (4,5,6) true)]

def tracermpmpppmp : List SignStep :=
  [.outside (.support 2 7 true) ⟨(0,1,5),[],7,(Bracket.fact (5,0,7) true)⟩,
   .outside (.support 3 8 true) ⟨(0,1,5),[],8,(Bracket.fact (1,5,8) true)⟩,
   .outside (.support 4 9 true) ⟨(0,2,5),[],9,(Bracket.fact (5,0,9) false)⟩,
   .outside (.support 4 9 true) ⟨(0,5,6),[],9,(Bracket.fact (6,0,9) false)⟩,
   .outside (.support 3 8 true) ⟨(0,5,9),[],8,(Bracket.fact (5,9,8) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 8 4 true) ⟨(2,5,7),[],4,(Bracket.fact (5,7,4) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,8),[],0,(Bracket.fact (4,5,0) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,8),[],2,(Bracket.fact (5,8,2) false)⟩,
   .outside (.support 2 7 true) ⟨(4,5,8),[],7,(Bracket.fact (5,8,7) false)⟩,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,0,6) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,1,6) false),
   .plucker ⟨5,0,2,4,6⟩ (Bracket.fact (5,2,6) true),
   .plucker ⟨7,0,1,5,6⟩ (Bracket.fact (7,1,6) false),
   .plucker ⟨9,0,2,5,6⟩ (Bracket.fact (9,2,6) true)]

def tablermpmpppmp : List SFact := signConclusions (initial ++ pathrmpmpppmp) tracermpmpppmp

theorem replayrmpmpppmp : replaySigns (initial ++ pathrmpmpppmp) tracermpmpppmp = some tablermpmpppmp := by decide +kernel

def pathrmpmpppp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) true), (Bracket.fact (5,6,7) false), (Bracket.fact (0,5,8) true), (Bracket.fact (2,5,9) true), (Bracket.fact (5,6,9) true), (Bracket.fact (1,5,7) true)]

def tracermpmpppp : List SignStep :=
  [.outside (.support 3 8 true) ⟨(0,1,5),[],8,(Bracket.fact (1,5,8) true)⟩,
   .outside (.support 4 9 true) ⟨(0,2,5),[],9,(Bracket.fact (5,0,9) false)⟩,
   .outside (.support 4 9 true) ⟨(0,5,6),[],9,(Bracket.fact (6,0,9) false)⟩,
   .outside (.support 3 8 true) ⟨(0,5,9),[],8,(Bracket.fact (5,9,8) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,5),[],7,(Bracket.fact (4,5,7) true)⟩,
   .outside (.support 2 7 true) ⟨(1,5,8),[],7,(Bracket.fact (5,8,7) false)⟩,
   .outside (.support 2 7 true) ⟨(1,5,9),[],7,(Bracket.fact (5,9,7) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,8),[],0,(Bracket.fact (4,5,0) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,8),[],2,(Bracket.fact (5,8,2) false)⟩,
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,1,6) false),
   .plucker ⟨9,0,2,5,6⟩ (Bracket.fact (9,2,6) true)]

def tablermpmpppp : List SFact := signConclusions (initial ++ pathrmpmpppp) tracermpmpppp

theorem replayrmpmpppp : replaySigns (initial ++ pathrmpmpppp) tracermpmpppp = some tablermpmpppp := by decide +kernel

def pathrmppm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) true), (Bracket.fact (5,6,7) true), (Bracket.fact (0,5,8) false)]

def tracermppm : List SignStep :=
  [.outside (.support 3 8 true) ⟨(0,2,5),[],8,(Bracket.fact (2,5,8) false)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(2,5,7),[],8,(Bracket.fact (5,7,8) true)⟩,
   .outside (.support 8 4 true) ⟨(2,5,7),[],4,(Bracket.fact (5,7,4) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (3,5,0) true)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 0 2 true) ⟨(5,7,8),[],0,(Bracket.fact (5,7,0) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,2,6) false),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,4,5,6⟩ (Bracket.fact (7,4,6) true),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,4,6) true)]

def tablermppm : List SFact := signConclusions (initial ++ pathrmppm) tracermppm

theorem replayrmppm : replaySigns (initial ++ pathrmppm) tracermppm = some tablermppm := by decide +kernel

def pathrmpppm : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) true), (Bracket.fact (5,6,7) true), (Bracket.fact (0,5,8) true), (Bracket.fact (5,6,9) false)]

def tracermpppm : List SignStep :=
  [.outside (.support 3 8 true) ⟨(0,1,5),[],8,(Bracket.fact (1,5,8) true)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(1,5,9),[],8,(Bracket.fact (5,9,8) false)⟩,
   .outside (.support 8 4 true) ⟨(2,5,7),[],4,(Bracket.fact (5,7,4) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,8),[],0,(Bracket.fact (4,5,0) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,8),[],2,(Bracket.fact (5,8,2) false)⟩,
   .outside (.support 2 7 true) ⟨(4,5,8),[],7,(Bracket.fact (5,8,7) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .plucker ⟨5,0,4,6,9⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,2,4,6,7⟩ (Bracket.fact (5,2,6) false),
   .plucker ⟨6,0,2,5,7⟩ (Bracket.fact (6,0,7) true),
   .plucker ⟨6,4,5,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,2,5,6⟩ (Bracket.fact (7,0,5) false),
   .plucker ⟨7,0,4,5,6⟩ (Bracket.fact (7,4,6) true),
   .plucker ⟨7,0,4,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,6) false),
   .plucker ⟨9,1,3,5,6⟩ (Bracket.fact (9,3,6) false),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,4,6) true)]

def tablermpppm : List SFact := signConclusions (initial ++ pathrmpppm) tracermpppm

theorem replayrmpppm : replaySigns (initial ++ pathrmpppm) tracermpppm = some tablermpppm := by decide +kernel

def pathrmpppp : List SFact := [(Bracket.fact (1,3,5) false), (Bracket.fact (2,4,5) true), (Bracket.fact (5,6,7) true), (Bracket.fact (0,5,8) true), (Bracket.fact (5,6,9) true)]

def tracermpppp : List SignStep :=
  [.outside (.support 3 8 true) ⟨(0,1,5),[],8,(Bracket.fact (1,5,8) true)⟩,
   .outside (.support 7 3 true) ⟨(1,5,9),[],3,(Bracket.fact (5,9,3) false)⟩,
   .outside (.support 3 8 true) ⟨(1,5,9),[],8,(Bracket.fact (5,9,8) false)⟩,
   .outside (.support 8 4 true) ⟨(2,5,7),[],4,(Bracket.fact (5,7,4) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,8),[],0,(Bracket.fact (4,5,0) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,8),[],2,(Bracket.fact (5,8,2) false)⟩,
   .outside (.support 2 7 true) ⟨(4,5,8),[],7,(Bracket.fact (5,8,7) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,1,6) false),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,0,9) false),
   .plucker ⟨7,2,4,5,6⟩ (Bracket.fact (7,4,6) true),
   .plucker ⟨7,2,4,6,8⟩ (Bracket.fact (7,6,8) false)]

def tablermpppp : List SFact := signConclusions (initial ++ pathrmpppp) tracermpppp

theorem replayrmpppp : replaySigns (initial ++ pathrmpppp) tracermpppp = some tablermpppp := by decide +kernel

def pathrpmmm : List SFact := [(Bracket.fact (1,3,5) true), (Bracket.fact (5,6,8) false), (Bracket.fact (2,5,8) false), (Bracket.fact (1,6,7) false)]

def tracerpmmm : List SignStep :=
  [.outside (.support 7 3 true) ⟨(0,1,5),[],3,(Bracket.fact (5,0,3) true)⟩,
   .outside (.support 2 7 true) ⟨(0,1,6),[],7,(Bracket.fact (6,0,7) true)⟩,
   .outside (.support 3 8 true) ⟨(2,5,7),[],8,(Bracket.fact (5,7,8) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,7),[],0,(Bracket.fact (5,7,0) false)⟩,
   .outside (.support 9 1 true) ⟨(3,5,7),[],1,(Bracket.fact (5,7,1) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(1,3,4),[],6,(Bracket.fact (1,3,6) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨1,0,3,5,6⟩ (Bracket.fact (1,5,6) false),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,0,1,2,6⟩ (Bracket.fact (5,2,6) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,2,6,8⟩ (Bracket.fact (5,1,8) false),
   .plucker ⟨5,1,4,6,8⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,1,4,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,1,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,5,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨8,1,2,5,6⟩ (Bracket.fact (8,2,6) false)]

def tablerpmmm : List SFact := signConclusions (initial ++ pathrpmmm) tracerpmmm

theorem replayrpmmm : replaySigns (initial ++ pathrpmmm) tracerpmmm = some tablerpmmm := by decide +kernel

def pathrpmmp : List SFact := [(Bracket.fact (1,3,5) true), (Bracket.fact (5,6,8) false), (Bracket.fact (2,5,8) false), (Bracket.fact (1,6,7) true)]

def tracerpmmp : List SignStep :=
  [.outside (.support 7 3 true) ⟨(0,1,5),[],3,(Bracket.fact (5,0,3) true)⟩,
   .outside (.support 2 7 true) ⟨(1,4,6),[],7,(Bracket.fact (4,6,7) true)⟩,
   .outside (.support 2 7 true) ⟨(1,6,9),[],7,(Bracket.fact (6,9,7) false)⟩,
   .outside (.support 3 8 true) ⟨(2,5,7),[],8,(Bracket.fact (5,7,8) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,7),[],0,(Bracket.fact (5,7,0) false)⟩,
   .outside (.support 9 1 true) ⟨(3,5,7),[],1,(Bracket.fact (5,7,1) false)⟩,
   .outside (.support 4 9 true) ⟨(3,6,7),[],9,(Bracket.fact (3,6,9) false)⟩,
   .outside (.support 9 1 true) ⟨(3,6,7),[],1,(Bracket.fact (3,6,1) false)⟩,
   .outside (.support 4 9 true) ⟨(3,6,8),[],9,(Bracket.fact (6,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) true)⟩,
   .outside (.support 2 7 true) ⟨(4,6,8),[],7,(Bracket.fact (6,8,7) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨1,0,3,5,6⟩ (Bracket.fact (1,5,6) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨5,0,1,2,6⟩ (Bracket.fact (5,2,6) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,2,6,8⟩ (Bracket.fact (5,1,8) false),
   .plucker ⟨5,1,4,6,8⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,1,4,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨8,1,2,5,6⟩ (Bracket.fact (8,2,6) false)]

def tablerpmmp : List SFact := signConclusions (initial ++ pathrpmmp) tracerpmmp

theorem replayrpmmp : replaySigns (initial ++ pathrpmmp) tracerpmmp = some tablerpmmp := by decide +kernel

def pathrpmp : List SFact := [(Bracket.fact (1,3,5) true), (Bracket.fact (5,6,8) false), (Bracket.fact (2,5,8) true)]

def tracerpmp : List SignStep :=
  [.outside (.support 7 3 true) ⟨(0,1,5),[],3,(Bracket.fact (5,0,3) true)⟩,
   .outside (.support 3 8 true) ⟨(0,2,5),[],8,(Bracket.fact (5,0,8) false)⟩,
   .outside (.support 3 8 true) ⟨(1,2,5),[],8,(Bracket.fact (5,1,8) false)⟩,
   .outside (.support 3 8 true) ⟨(1,5,9),[],8,(Bracket.fact (5,9,8) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,7),[],0,(Bracket.fact (5,7,0) false)⟩,
   .outside (.support 9 1 true) ⟨(3,5,7),[],1,(Bracket.fact (5,7,1) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,8),[],0,(Bracket.fact (4,5,0) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,8),[],2,(Bracket.fact (4,5,2) false)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],0,(Bracket.fact (5,9,0) true)⟩,
   .outside (.support 0 2 true) ⟨(4,5,9),[],2,(Bracket.fact (5,9,2) true)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(1,3,4),[],6,(Bracket.fact (1,3,6) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(2,3,4),[],6,(Bracket.fact (4,2,6) false)⟩,
   .outside (.capacity [5] true (89947/157000) .box) ⟨(2,3,8),[],6,(Bracket.fact (8,2,6) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨1,0,3,5,6⟩ (Bracket.fact (1,5,6) false),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,1,2,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,1,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) true)]

def tablerpmp : List SFact := signConclusions (initial ++ pathrpmp) tracerpmp

theorem replayrpmp : replaySigns (initial ++ pathrpmp) tracerpmp = some tablerpmp := by decide +kernel

def pathrppm : List SFact := [(Bracket.fact (1,3,5) true), (Bracket.fact (5,6,8) true), (Bracket.fact (1,6,7) false)]

def tracerppm : List SignStep :=
  [.outside (.support 7 3 true) ⟨(0,1,5),[],3,(Bracket.fact (5,0,3) true)⟩,
   .outside (.support 2 7 true) ⟨(0,1,6),[],7,(Bracket.fact (6,0,7) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,7),[],0,(Bracket.fact (5,7,0) false)⟩,
   .outside (.support 9 1 true) ⟨(3,5,7),[],1,(Bracket.fact (5,7,1) false)⟩,
   .outside (.capacity [5] true (157/250) .box) ⟨(1,3,4),[],6,(Bracket.fact (1,3,6) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨1,0,3,5,6⟩ (Bracket.fact (1,5,6) false),
   .plucker ⟨1,0,3,6,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,0,1,2,6⟩ (Bracket.fact (5,2,6) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,2,3,6,8⟩ (Bracket.fact (5,2,8) true),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,1,4,8,9⟩ (Bracket.fact (6,8,9) true)]

def tablerppm : List SFact := signConclusions (initial ++ pathrppm) tracerppm

theorem replayrppm : replaySigns (initial ++ pathrppm) tracerppm = some tablerppm := by decide +kernel

def pathrpppm : List SFact := [(Bracket.fact (1,3,5) true), (Bracket.fact (5,6,8) true), (Bracket.fact (1,6,7) true), (Bracket.fact (3,5,9) false)]

def tracerpppm : List SignStep :=
  [.outside (.support 7 3 true) ⟨(0,1,5),[],3,(Bracket.fact (5,0,3) true)⟩,
   .outside (.support 2 7 true) ⟨(1,4,6),[],7,(Bracket.fact (4,6,7) true)⟩,
   .outside (.support 2 7 true) ⟨(1,6,9),[],7,(Bracket.fact (6,9,7) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,7),[],0,(Bracket.fact (5,7,0) false)⟩,
   .outside (.support 9 1 true) ⟨(3,5,7),[],1,(Bracket.fact (5,7,1) false)⟩,
   .outside (.support 4 9 true) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.support 4 9 true) ⟨(3,6,7),[],9,(Bracket.fact (3,6,9) false)⟩,
   .outside (.support 9 1 true) ⟨(3,6,7),[],1,(Bracket.fact (3,6,1) false)⟩,
   .outside (.support 4 9 true) ⟨(3,6,8),[],9,(Bracket.fact (6,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) true)⟩,
   .outside (.support 2 7 true) ⟨(4,6,8),[],7,(Bracket.fact (6,8,7) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨1,0,3,5,6⟩ (Bracket.fact (1,5,6) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨5,0,1,2,6⟩ (Bracket.fact (5,2,6) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,2,3,6,8⟩ (Bracket.fact (5,2,8) true),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,2,8) true)]

def tablerpppm : List SFact := signConclusions (initial ++ pathrpppm) tracerpppm

theorem replayrpppm : replaySigns (initial ++ pathrpppm) tracerpppm = some tablerpppm := by decide +kernel

def pathrpppp : List SFact := [(Bracket.fact (1,3,5) true), (Bracket.fact (5,6,8) true), (Bracket.fact (1,6,7) true), (Bracket.fact (3,5,9) true)]

def tracerpppp : List SignStep :=
  [.outside (.support 7 3 true) ⟨(0,1,5),[],3,(Bracket.fact (5,0,3) true)⟩,
   .outside (.support 4 9 true) ⟨(0,3,5),[],9,(Bracket.fact (5,0,9) false)⟩,
   .outside (.support 2 7 true) ⟨(1,4,6),[],7,(Bracket.fact (4,6,7) true)⟩,
   .outside (.support 2 7 true) ⟨(1,6,9),[],7,(Bracket.fact (6,9,7) false)⟩,
   .outside (.support 4 9 true) ⟨(2,3,5),[],9,(Bracket.fact (5,2,9) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,7),[],0,(Bracket.fact (5,7,0) false)⟩,
   .outside (.support 4 9 true) ⟨(3,5,7),[],9,(Bracket.fact (5,7,9) false)⟩,
   .outside (.support 9 1 true) ⟨(3,5,7),[],1,(Bracket.fact (5,7,1) false)⟩,
   .outside (.support 4 9 true) ⟨(3,6,7),[],9,(Bracket.fact (3,6,9) false)⟩,
   .outside (.support 9 1 true) ⟨(3,6,7),[],1,(Bracket.fact (3,6,1) false)⟩,
   .outside (.support 4 9 true) ⟨(3,6,8),[],9,(Bracket.fact (6,8,9) true)⟩,
   .outside (.support 9 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) true)⟩,
   .outside (.support 2 7 true) ⟨(4,6,8),[],7,(Bracket.fact (6,8,7) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨1,0,3,5,6⟩ (Bracket.fact (1,5,6) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨5,0,1,2,6⟩ (Bracket.fact (5,2,6) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,2,3,6,8⟩ (Bracket.fact (5,2,8) true),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,2,8) true)]

def tablerpppp : List SFact := signConclusions (initial ++ pathrpppp) tracerpppp

theorem replayrpppp : replaySigns (initial ++ pathrpppp) tracerpppp = some tablerpppp := by decide +kernel

def pathroot : List SFact := []

def traceroot : List SignStep :=
  []

def tableroot : List SFact := signConclusions (initial ++ pathroot) traceroot

theorem replayroot : replaySigns (initial ++ pathroot) traceroot = some tableroot := by decide +kernel

def pathFacts : ℕ → List SFact
  | 0 => pathrmmmmmmmmmmm
  | 1 => pathrmmmmmmmmmmp
  | 2 => pathrmmmmmmmmmpm
  | 3 => pathrmmmmmmmmmpp
  | 4 => pathrmmmmmmmmpm
  | 5 => pathrmmmmmmmmppm
  | 6 => pathrmmmmmmmmppp
  | 7 => pathrmmmmmmmp
  | 8 => pathrmmmmmmpmmm
  | 9 => pathrmmmmmmpmmpmmm
  | 10 => pathrmmmmmmpmmpmmpm
  | 11 => pathrmmmmmmpmmpmmpp
  | 12 => pathrmmmmmmpmmpmpm
  | 13 => pathrmmmmmmpmmpmpp
  | 14 => pathrmmmmmmpmmpp
  | 15 => pathrmmmmmmpmp
  | 16 => pathrmmmmmmppmm
  | 17 => pathrmmmmmmppmpmm
  | 18 => pathrmmmmmmppmpmpm
  | 19 => pathrmmmmmmppmpmppm
  | 20 => pathrmmmmmmppmpmppp
  | 21 => pathrmmmmmmppmppmmm
  | 22 => pathrmmmmmmppmppmmp
  | 23 => pathrmmmmmmppmppmpm
  | 24 => pathrmmmmmmppmppmpp
  | 25 => pathrmmmmmmppmpppm
  | 26 => pathrmmmmmmppmppppm
  | 27 => pathrmmmmmmppmppppp
  | 28 => pathrmmmmmmppp
  | 29 => pathrmmmmmpmmm
  | 30 => pathrmmmmmpmmp
  | 31 => pathrmmmmmpmpm
  | 32 => pathrmmmmmpmpp
  | 33 => pathrmmmmmpp
  | 34 => pathrmmmmp
  | 35 => pathrmmmp
  | 36 => pathrmmpmmm
  | 37 => pathrmmpmmp
  | 38 => pathrmmpmpm
  | 39 => pathrmmpmpp
  | 40 => pathrmmppm
  | 41 => pathrmmppp
  | 42 => pathrmpmmm
  | 43 => pathrmpmmp
  | 44 => pathrmpmpm
  | 45 => pathrmpmppm
  | 46 => pathrmpmpppmm
  | 47 => pathrmpmpppmp
  | 48 => pathrmpmpppp
  | 49 => pathrmppm
  | 50 => pathrmpppm
  | 51 => pathrmpppp
  | 52 => pathrpmmm
  | 53 => pathrpmmp
  | 54 => pathrpmp
  | 55 => pathrppm
  | 56 => pathrpppm
  | 57 => pathrpppp
  | _ => []

def signTrace : ℕ → List SignStep
  | 0 => tracermmmmmmmmmmm
  | 1 => tracermmmmmmmmmmp
  | 2 => tracermmmmmmmmmpm
  | 3 => tracermmmmmmmmmpp
  | 4 => tracermmmmmmmmpm
  | 5 => tracermmmmmmmmppm
  | 6 => tracermmmmmmmmppp
  | 7 => tracermmmmmmmp
  | 8 => tracermmmmmmpmmm
  | 9 => tracermmmmmmpmmpmmm
  | 10 => tracermmmmmmpmmpmmpm
  | 11 => tracermmmmmmpmmpmmpp
  | 12 => tracermmmmmmpmmpmpm
  | 13 => tracermmmmmmpmmpmpp
  | 14 => tracermmmmmmpmmpp
  | 15 => tracermmmmmmpmp
  | 16 => tracermmmmmmppmm
  | 17 => tracermmmmmmppmpmm
  | 18 => tracermmmmmmppmpmpm
  | 19 => tracermmmmmmppmpmppm
  | 20 => tracermmmmmmppmpmppp
  | 21 => tracermmmmmmppmppmmm
  | 22 => tracermmmmmmppmppmmp
  | 23 => tracermmmmmmppmppmpm
  | 24 => tracermmmmmmppmppmpp
  | 25 => tracermmmmmmppmpppm
  | 26 => tracermmmmmmppmppppm
  | 27 => tracermmmmmmppmppppp
  | 28 => tracermmmmmmppp
  | 29 => tracermmmmmpmmm
  | 30 => tracermmmmmpmmp
  | 31 => tracermmmmmpmpm
  | 32 => tracermmmmmpmpp
  | 33 => tracermmmmmpp
  | 34 => tracermmmmp
  | 35 => tracermmmp
  | 36 => tracermmpmmm
  | 37 => tracermmpmmp
  | 38 => tracermmpmpm
  | 39 => tracermmpmpp
  | 40 => tracermmppm
  | 41 => tracermmppp
  | 42 => tracermpmmm
  | 43 => tracermpmmp
  | 44 => tracermpmpm
  | 45 => tracermpmppm
  | 46 => tracermpmpppmm
  | 47 => tracermpmpppmp
  | 48 => tracermpmpppp
  | 49 => tracermppm
  | 50 => tracermpppm
  | 51 => tracermpppp
  | 52 => tracerpmmm
  | 53 => tracerpmmp
  | 54 => tracerpmp
  | 55 => tracerppm
  | 56 => tracerpppm
  | 57 => tracerpppp
  | _ => []

def knownSigns : ℕ → List SFact
  | 0 => tablermmmmmmmmmmm
  | 1 => tablermmmmmmmmmmp
  | 2 => tablermmmmmmmmmpm
  | 3 => tablermmmmmmmmmpp
  | 4 => tablermmmmmmmmpm
  | 5 => tablermmmmmmmmppm
  | 6 => tablermmmmmmmmppp
  | 7 => tablermmmmmmmp
  | 8 => tablermmmmmmpmmm
  | 9 => tablermmmmmmpmmpmmm
  | 10 => tablermmmmmmpmmpmmpm
  | 11 => tablermmmmmmpmmpmmpp
  | 12 => tablermmmmmmpmmpmpm
  | 13 => tablermmmmmmpmmpmpp
  | 14 => tablermmmmmmpmmpp
  | 15 => tablermmmmmmpmp
  | 16 => tablermmmmmmppmm
  | 17 => tablermmmmmmppmpmm
  | 18 => tablermmmmmmppmpmpm
  | 19 => tablermmmmmmppmpmppm
  | 20 => tablermmmmmmppmpmppp
  | 21 => tablermmmmmmppmppmmm
  | 22 => tablermmmmmmppmppmmp
  | 23 => tablermmmmmmppmppmpm
  | 24 => tablermmmmmmppmppmpp
  | 25 => tablermmmmmmppmpppm
  | 26 => tablermmmmmmppmppppm
  | 27 => tablermmmmmmppmppppp
  | 28 => tablermmmmmmppp
  | 29 => tablermmmmmpmmm
  | 30 => tablermmmmmpmmp
  | 31 => tablermmmmmpmpm
  | 32 => tablermmmmmpmpp
  | 33 => tablermmmmmpp
  | 34 => tablermmmmp
  | 35 => tablermmmp
  | 36 => tablermmpmmm
  | 37 => tablermmpmmp
  | 38 => tablermmpmpm
  | 39 => tablermmpmpp
  | 40 => tablermmppm
  | 41 => tablermmppp
  | 42 => tablermpmmm
  | 43 => tablermpmmp
  | 44 => tablermpmpm
  | 45 => tablermpmppm
  | 46 => tablermpmpppmm
  | 47 => tablermpmpppmp
  | 48 => tablermpmpppp
  | 49 => tablermppm
  | 50 => tablermpppm
  | 51 => tablermpppp
  | 52 => tablerpmmm
  | 53 => tablerpmmp
  | 54 => tablerpmp
  | 55 => tablerppm
  | 56 => tablerpppm
  | 57 => tablerpppp
  | _ => []

def tree : Cover.Tree Pentagon.Split :=
  .node ⟨(1,3,5),by decide⟩ [
    .node ⟨(2,4,5),by decide⟩ [
      .node ⟨(1,3,6),by decide⟩ [
        .node ⟨(0,3,5),by decide⟩ [
          .node ⟨(0,4,6),by decide⟩ [
            .node ⟨(1,5,6),by decide⟩ [
              .node ⟨(7,5,6),by decide⟩ [
                .node ⟨(0,5,7),by decide⟩ [
                  .node ⟨(0,6,8),by decide⟩ [
                    .node ⟨(2,5,8),by decide⟩ [
                      .node ⟨(2,6,9),by decide⟩ [
                        .closed 0,
                        .closed 1],
                      .node ⟨(2,6,9),by decide⟩ [
                        .closed 2,
                        .closed 3]],
                    .node ⟨(2,5,8),by decide⟩ [
                      .closed 4,
                      .node ⟨(2,6,9),by decide⟩ [
                        .closed 5,
                        .closed 6]]],
                  .closed 7],
                .node ⟨(0,6,8),by decide⟩ [
                  .node ⟨(1,5,7),by decide⟩ [
                    .node ⟨(1,6,7),by decide⟩ [
                      .closed 8,
                      .node ⟨(2,5,8),by decide⟩ [
                        .node ⟨(2,6,9),by decide⟩ [
                          .node ⟨(4,5,7),by decide⟩ [
                            .closed 9,
                            .node ⟨(5,7,9),by decide⟩ [
                              .closed 10,
                              .closed 11]],
                          .node ⟨(4,5,7),by decide⟩ [
                            .closed 12,
                            .closed 13]],
                        .closed 14]],
                    .closed 15],
                  .node ⟨(1,5,7),by decide⟩ [
                    .node ⟨(1,6,7),by decide⟩ [
                      .closed 16,
                      .node ⟨(2,5,8),by decide⟩ [
                        .node ⟨(2,6,9),by decide⟩ [
                          .closed 17,
                          .node ⟨(4,5,7),by decide⟩ [
                            .closed 18,
                            .node ⟨(5,7,9),by decide⟩ [
                              .closed 19,
                              .closed 20]]],
                        .node ⟨(2,6,9),by decide⟩ [
                          .node ⟨(4,5,7),by decide⟩ [
                            .node ⟨(5,7,8),by decide⟩ [
                              .closed 21,
                              .closed 22],
                            .node ⟨(5,7,9),by decide⟩ [
                              .closed 23,
                              .closed 24]],
                          .node ⟨(4,5,7),by decide⟩ [
                            .closed 25,
                            .node ⟨(5,7,9),by decide⟩ [
                              .closed 26,
                              .closed 27]]]]],
                    .closed 28]]],
              .node ⟨(7,5,6),by decide⟩ [
                .node ⟨(9,5,6),by decide⟩ [
                  .node ⟨(0,5,7),by decide⟩ [
                    .closed 29,
                    .closed 30],
                  .node ⟨(0,5,7),by decide⟩ [
                    .closed 31,
                    .closed 32]],
                .closed 33]],
            .closed 34],
          .closed 35],
        .node ⟨(2,5,8),by decide⟩ [
          .node ⟨(5,6,7),by decide⟩ [
            .node ⟨(1,5,7),by decide⟩ [
              .closed 36,
              .closed 37],
            .node ⟨(1,6,8),by decide⟩ [
              .closed 38,
              .closed 39]],
          .node ⟨(5,6,7),by decide⟩ [
            .closed 40,
            .closed 41]]],
      .node ⟨(5,6,7),by decide⟩ [
        .node ⟨(0,5,8),by decide⟩ [
          .node ⟨(0,4,6),by decide⟩ [
            .closed 42,
            .closed 43],
          .node ⟨(2,5,9),by decide⟩ [
            .closed 44,
            .node ⟨(5,6,9),by decide⟩ [
              .closed 45,
              .node ⟨(1,5,7),by decide⟩ [
                .node ⟨(4,5,6),by decide⟩ [
                  .closed 46,
                  .closed 47],
                .closed 48]]]],
        .node ⟨(0,5,8),by decide⟩ [
          .closed 49,
          .node ⟨(5,6,9),by decide⟩ [
            .closed 50,
            .closed 51]]]],
    .node ⟨(5,6,8),by decide⟩ [
      .node ⟨(2,5,8),by decide⟩ [
        .node ⟨(1,6,7),by decide⟩ [
          .closed 52,
          .closed 53],
        .closed 54],
      .node ⟨(1,6,7),by decide⟩ [
        .closed 55,
        .node ⟨(3,5,9),by decide⟩ [
          .closed 56,
          .closed 57]]]]

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
