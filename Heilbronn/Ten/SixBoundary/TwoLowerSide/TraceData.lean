module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Signs

/-! The 107 nodes of the printed orientation tree. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cover SignTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def assumptionsX0000 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialX0000 : List SFact := assumptionsX0000 ++ startingSigns .right false

def deduceX0000 : List Deduction :=
  [.plucker ⟨3,0,2,4,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) true),
   .plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) true),
   .plucker ⟨4,3,5,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,3,5,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,3,5,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,4,9⟩ (Bracket.fact (5,0,9) true),
   .plucker ⟨5,2,3,4,9⟩ (Bracket.fact (5,2,9) true),
   .plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,3,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨6,3,4,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,3,1,7,8⟩ (Bracket.fact (6,7,8) false)]

def signsX0000 : List SFact := (replay initialX0000 deduceX0000).getD []

theorem traceX0000_checked : replay initialX0000 deduceX0000 = some signsX0000 := by
  decide +kernel

def assumptionsX0001 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialX0001 : List SFact := assumptionsX0001 ++ startingSigns .right false

def deduceX0001 : List Deduction :=
  [.plucker ⟨3,0,2,4,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) true),
   .plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) true),
   .plucker ⟨4,3,5,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,3,5,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,3,5,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,4,9⟩ (Bracket.fact (5,0,9) true),
   .plucker ⟨5,2,3,4,9⟩ (Bracket.fact (5,2,9) true),
   .plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,3,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false)]

def signsX0001 : List SFact := (replay initialX0001 deduceX0001).getD []

theorem traceX0001_checked : replay initialX0001 deduceX0001 = some signsX0001 := by
  decide +kernel

def assumptionsX0002 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) false]

def initialX0002 : List SFact := assumptionsX0002 ++ startingSigns .right false

def deduceX0002 : List Deduction :=
  [.plucker ⟨3,0,2,4,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) true),
   .plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) true),
   .plucker ⟨4,3,5,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,3,5,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,3,5,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,4,9⟩ (Bracket.fact (5,0,9) true),
   .plucker ⟨5,2,3,4,9⟩ (Bracket.fact (5,2,9) true),
   .plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,3,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨6,0,3,4,7⟩ (Bracket.fact (6,0,4) true),
   .plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,2,3,4,7⟩ (Bracket.fact (6,2,4) true),
   .plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨7,0,3,4,6⟩ (Bracket.fact (7,0,4) true),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,9) true),
   .plucker ⟨7,2,3,4,6⟩ (Bracket.fact (7,2,4) true),
   .plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,9) true)]

def signsX0002 : List SFact := (replay initialX0002 deduceX0002).getD []

theorem traceX0002_checked : replay initialX0002 deduceX0002 = some signsX0002 := by
  decide +kernel

def assumptionsX0003 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialX0003 : List SFact := assumptionsX0003 ++ startingSigns .right false

def deduceX0003 : List Deduction :=
  [.plucker ⟨3,0,2,4,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) true),
   .plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) true),
   .plucker ⟨4,3,5,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,3,5,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,3,5,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,4,9⟩ (Bracket.fact (5,0,9) true),
   .plucker ⟨5,2,3,4,9⟩ (Bracket.fact (5,2,9) true),
   .plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,3,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨6,0,3,4,7⟩ (Bracket.fact (6,0,4) true),
   .plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨6,0,3,5,7⟩ (Bracket.fact (6,0,5) true),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,2,3,4,7⟩ (Bracket.fact (6,2,4) true),
   .plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,2,3,5,7⟩ (Bracket.fact (6,2,5) true),
   .plucker ⟨7,0,3,4,6⟩ (Bracket.fact (7,0,4) true),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,9) true),
   .plucker ⟨7,0,3,5,6⟩ (Bracket.fact (7,0,5) true),
   .plucker ⟨7,2,3,4,6⟩ (Bracket.fact (7,2,4) true),
   .plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,9) true),
   .plucker ⟨7,2,3,5,6⟩ (Bracket.fact (7,2,5) true)]

def signsX0003 : List SFact := (replay initialX0003 deduceX0003).getD []

theorem traceX0003_checked : replay initialX0003 deduceX0003 = some signsX0003 := by
  decide +kernel

def assumptionsX0004 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialX0004 : List SFact := assumptionsX0004 ++ startingSigns .right true

def deduceX0004 : List Deduction :=
  [.plucker ⟨2,0,4,1,6⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,5,1,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,2,4,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) true),
   .plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) true),
   .plucker ⟨4,2,3,6,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,2,5,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,2,5,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,3,5,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,4,9⟩ (Bracket.fact (5,0,9) true),
   .plucker ⟨5,2,3,4,9⟩ (Bracket.fact (5,2,9) true),
   .plucker ⟨5,2,3,6,7⟩ (Bracket.fact (5,2,7) false),
   .plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,2,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,2,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,0,4) true),
   .plucker ⟨6,0,2,5,7⟩ (Bracket.fact (6,0,5) true),
   .plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,2,3,1,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,0,4) true),
   .plucker ⟨7,0,2,5,6⟩ (Bracket.fact (7,0,5) true),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,9) true),
   .plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,9) true)]

def signsX0004 : List SFact := (replay initialX0004 deduceX0004).getD []

theorem traceX0004_checked : replay initialX0004 deduceX0004 = some signsX0004 := by
  decide +kernel

def assumptionsX0005 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) true]

def initialX0005 : List SFact := assumptionsX0005 ++ startingSigns .right true

def deduceX0005 : List Deduction :=
  [.plucker ⟨2,0,4,1,6⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,5,1,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,2,4,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) true),
   .plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) true),
   .plucker ⟨4,2,3,6,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,2,5,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,2,5,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,3,5,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,4,9⟩ (Bracket.fact (5,0,9) true),
   .plucker ⟨5,2,3,4,9⟩ (Bracket.fact (5,2,9) true),
   .plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,2,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,0,4) true),
   .plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,2,3,1,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,0,4) true),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,9) true),
   .plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,9) true)]

def signsX0005 : List SFact := (replay initialX0005 deduceX0005).getD []

theorem traceX0005_checked : replay initialX0005 deduceX0005 = some signsX0005 := by
  decide +kernel

def assumptionsX0006 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialX0006 : List SFact := assumptionsX0006 ++ startingSigns .right true

def deduceX0006 : List Deduction :=
  [.plucker ⟨2,0,4,1,6⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,5,1,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,2,4,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) true),
   .plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) true),
   .plucker ⟨4,2,5,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,3,5,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,3,5,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,4,9⟩ (Bracket.fact (5,0,9) true),
   .plucker ⟨5,2,3,4,9⟩ (Bracket.fact (5,2,9) true),
   .plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,2,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,2,3,1,8⟩ (Bracket.fact (6,2,8) true)]

def signsX0006 : List SFact := (replay initialX0006 deduceX0006).getD []

theorem traceX0006_checked : replay initialX0006 deduceX0006 = some signsX0006 := by
  decide +kernel

def assumptionsX0007 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0007 : List SFact := assumptionsX0007 ++ signsX0006

theorem conflictX0007 : Bracket.read (4,8,9) (signsX0006) = some true := by
  decide +kernel

def assumptionsX0008 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0008 : List SFact := assumptionsX0008 ++ signsX0006

def deduceX0008 : List Deduction :=
  [.plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,2,4,8,9⟩ (Bracket.fact (5,2,8) true),
   .plucker ⟨5,2,1,6,8⟩ (Bracket.fact (5,6,8) true),
   .plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,8) true),
   .plucker ⟨5,3,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨8,0,3,5,9⟩ (Bracket.fact (8,0,9) true),
   .plucker ⟨8,2,3,5,9⟩ (Bracket.fact (8,2,9) true),
   .plucker ⟨8,2,5,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,3,5,7,9⟩ (Bracket.fact (8,7,9) true)]

def signsX0008 : List SFact := (replay initialX0008 deduceX0008).getD []

theorem traceX0008_checked : replay initialX0008 deduceX0008 = some signsX0008 := by
  decide +kernel

def assumptionsX0009 : List SFact := [Bracket.fact (6,7,8) true]

def initialX0009 : List SFact := assumptionsX0009 ++ signsX0008

def deduceX0009 : List Deduction :=
  []

def signsX0009 : List SFact := (replay initialX0009 deduceX0009).getD []

theorem traceX0009_checked : replay initialX0009 deduceX0009 = some signsX0009 := by
  decide +kernel

def assumptionsX0010 : List SFact := [Bracket.fact (6,7,9) true]

def initialX0010 : List SFact := assumptionsX0010 ++ signsX0009

def deduceX0010 : List Deduction :=
  []

def signsX0010 : List SFact := (replay initialX0010 deduceX0010).getD []

theorem traceX0010_checked : replay initialX0010 deduceX0010 = some signsX0010 := by
  decide +kernel

def assumptionsX0011 : List SFact := [Bracket.fact (6,7,9) false]

def initialX0011 : List SFact := assumptionsX0011 ++ signsX0009

def deduceX0011 : List Deduction :=
  [.plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true),
   .plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true)]

def signsX0011 : List SFact := (replay initialX0011 deduceX0011).getD []

theorem traceX0011_checked : replay initialX0011 deduceX0011 = some signsX0011 := by
  decide +kernel

def assumptionsX0012 : List SFact := [Bracket.fact (6,7,8) false]

def initialX0012 : List SFact := assumptionsX0012 ++ signsX0008

def deduceX0012 : List Deduction :=
  [.plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨6,0,7,8,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,2,4,7,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨7,0,3,6,8⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true),
   .plucker ⟨7,2,3,6,8⟩ (Bracket.fact (7,2,8) true),
   .plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true),
   .plucker ⟨7,3,4,6,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨8,3,4,1,6⟩ (Bracket.fact (8,4,1) true)]

def signsX0012 : List SFact := (replay initialX0012 deduceX0012).getD []

theorem traceX0012_checked : replay initialX0012 deduceX0012 = some signsX0012 := by
  decide +kernel

def assumptionsX0013 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialX0013 : List SFact := assumptionsX0013 ++ signsX0006

def deduceX0013 : List Deduction :=
  [.plucker ⟨8,0,3,1,9⟩ (Bracket.fact (8,0,9) true),
   .plucker ⟨8,2,3,1,9⟩ (Bracket.fact (8,2,9) true),
   .plucker ⟨8,2,1,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) true)]

def signsX0013 : List SFact := (replay initialX0013 deduceX0013).getD []

theorem traceX0013_checked : replay initialX0013 deduceX0013 = some signsX0013 := by
  decide +kernel

def assumptionsX0014 : List SFact := [Bracket.fact (6,7,8) true]

def initialX0014 : List SFact := assumptionsX0014 ++ signsX0013

def deduceX0014 : List Deduction :=
  []

def signsX0014 : List SFact := (replay initialX0014 deduceX0014).getD []

theorem traceX0014_checked : replay initialX0014 deduceX0014 = some signsX0014 := by
  decide +kernel

def assumptionsX0015 : List SFact := [Bracket.fact (6,7,9) true]

def initialX0015 : List SFact := assumptionsX0015 ++ signsX0014

def deduceX0015 : List Deduction :=
  []

def signsX0015 : List SFact := (replay initialX0015 deduceX0015).getD []

theorem traceX0015_checked : replay initialX0015 deduceX0015 = some signsX0015 := by
  decide +kernel

def assumptionsX0016 : List SFact := [Bracket.fact (6,7,9) false]

def initialX0016 : List SFact := assumptionsX0016 ++ signsX0014

def deduceX0016 : List Deduction :=
  [.plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true),
   .plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true)]

def signsX0016 : List SFact := (replay initialX0016 deduceX0016).getD []

theorem traceX0016_checked : replay initialX0016 deduceX0016 = some signsX0016 := by
  decide +kernel

def assumptionsX0017 : List SFact := [Bracket.fact (6,7,8) false]

def initialX0017 : List SFact := assumptionsX0017 ++ signsX0013

def deduceX0017 : List Deduction :=
  [.plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨6,0,7,8,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,2,4,7,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,2,5,7,8⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨7,0,3,6,8⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true),
   .plucker ⟨7,2,3,6,8⟩ (Bracket.fact (7,2,8) true),
   .plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true),
   .plucker ⟨7,3,4,6,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,3,5,6,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨8,3,4,1,6⟩ (Bracket.fact (8,4,1) true)]

def signsX0017 : List SFact := (replay initialX0017 deduceX0017).getD []

theorem traceX0017_checked : replay initialX0017 deduceX0017 = some signsX0017 := by
  decide +kernel

def assumptionsX0018 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialX0018 : List SFact := assumptionsX0018 ++ signsX0006

theorem conflictX0018 : Bracket.read (3,8,9) (signsX0006) = some false := by
  decide +kernel

def assumptionsX0019 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0019 : List SFact := assumptionsX0019 ++ signsX0006

theorem conflictX0019 : Bracket.read (3,8,9) (signsX0006) = some false := by
  decide +kernel

def assumptionsX0020 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialX0020 : List SFact := assumptionsX0020 ++ signsX0006

theorem conflictX0020 : Bracket.read (3,8,9) (signsX0006) = some false := by
  decide +kernel

def assumptionsX0021 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialX0021 : List SFact := assumptionsX0021 ++ signsX0006

theorem conflictX0021 : Bracket.read (4,8,9) (signsX0006) = some true := by
  decide +kernel

def assumptionsX0022 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0022 : List SFact := assumptionsX0022 ++ signsX0006

theorem conflictX0022 : Bracket.read (4,8,9) (signsX0006) = some true := by
  decide +kernel

def assumptionsX0023 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialX0023 : List SFact := assumptionsX0023 ++ signsX0006

def deduceX0023 : List Deduction :=
  [.plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,4,8) false)]

def signsX0023 : List SFact := (replay initialX0023 deduceX0023).getD []

theorem traceX0023_checked : replay initialX0023 deduceX0023 = some signsX0023 := by
  decide +kernel

def assumptionsX0024 : List SFact := [Bracket.fact (6,7,8) true]

def initialX0024 : List SFact := assumptionsX0024 ++ signsX0023

def deduceX0024 : List Deduction :=
  []

def signsX0024 : List SFact := (replay initialX0024 deduceX0024).getD []

theorem traceX0024_checked : replay initialX0024 deduceX0024 = some signsX0024 := by
  decide +kernel

def assumptionsX0025 : List SFact := [Bracket.fact (6,7,9) true]

def initialX0025 : List SFact := assumptionsX0025 ++ signsX0024

def deduceX0025 : List Deduction :=
  []

def signsX0025 : List SFact := (replay initialX0025 deduceX0025).getD []

theorem traceX0025_checked : replay initialX0025 deduceX0025 = some signsX0025 := by
  decide +kernel

def assumptionsX0026 : List SFact := [Bracket.fact (6,8,9) true]

def initialX0026 : List SFact := assumptionsX0026 ++ signsX0025

def deduceX0026 : List Deduction :=
  [.plucker ⟨6,2,4,8,9⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,2,5,8,9⟩ (Bracket.fact (6,5,8) false)]

def signsX0026 : List SFact := (replay initialX0026 deduceX0026).getD []

theorem traceX0026_checked : replay initialX0026 deduceX0026 = some signsX0026 := by
  decide +kernel

def assumptionsX0027 : List SFact := [Bracket.fact (7,8,9) true]

def initialX0027 : List SFact := assumptionsX0027 ++ signsX0026

def deduceX0027 : List Deduction :=
  [.plucker ⟨7,3,4,8,9⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,3,5,8,9⟩ (Bracket.fact (7,5,8) false)]

def signsX0027 : List SFact := (replay initialX0027 deduceX0027).getD []

theorem traceX0027_checked : replay initialX0027 deduceX0027 = some signsX0027 := by
  decide +kernel

def assumptionsX0028 : List SFact := [Bracket.fact (7,8,9) false]

def initialX0028 : List SFact := assumptionsX0028 ++ signsX0026

def deduceX0028 : List Deduction :=
  []

def signsX0028 : List SFact := (replay initialX0028 deduceX0028).getD []

theorem traceX0028_checked : replay initialX0028 deduceX0028 = some signsX0028 := by
  decide +kernel

def assumptionsX0029 : List SFact := [Bracket.fact (6,8,9) false]

def initialX0029 : List SFact := assumptionsX0029 ++ signsX0025

def deduceX0029 : List Deduction :=
  [.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) true),
   .plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) true)]

def signsX0029 : List SFact := (replay initialX0029 deduceX0029).getD []

theorem traceX0029_checked : replay initialX0029 deduceX0029 = some signsX0029 := by
  decide +kernel

def assumptionsX0030 : List SFact := [Bracket.fact (6,7,9) false]

def initialX0030 : List SFact := assumptionsX0030 ++ signsX0024

def deduceX0030 : List Deduction :=
  [.plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨6,2,7,8,9⟩ (Bracket.fact (6,8,9) false),
   .plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true),
   .plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true),
   .plucker ⟨7,3,6,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) true),
   .plucker ⟨9,0,2,6,8⟩ (Bracket.fact (9,0,8) false)]

def signsX0030 : List SFact := (replay initialX0030 deduceX0030).getD []

theorem traceX0030_checked : replay initialX0030 deduceX0030 = some signsX0030 := by
  decide +kernel

def assumptionsX0031 : List SFact := [Bracket.fact (6,7,8) false]

def initialX0031 : List SFact := assumptionsX0031 ++ signsX0023

def deduceX0031 : List Deduction :=
  [.plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,2,4,7,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,2,5,7,8⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨7,0,3,6,8⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,2,3,6,8⟩ (Bracket.fact (7,2,8) true),
   .plucker ⟨7,3,4,6,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,3,5,6,8⟩ (Bracket.fact (7,5,8) false)]

def signsX0031 : List SFact := (replay initialX0031 deduceX0031).getD []

theorem traceX0031_checked : replay initialX0031 deduceX0031 = some signsX0031 := by
  decide +kernel

def assumptionsX0032 : List SFact := [Bracket.fact (6,7,9) true]

def initialX0032 : List SFact := assumptionsX0032 ++ signsX0031

def deduceX0032 : List Deduction :=
  [.plucker ⟨6,2,7,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,3,6,8,9⟩ (Bracket.fact (7,8,9) true)]

def signsX0032 : List SFact := (replay initialX0032 deduceX0032).getD []

theorem traceX0032_checked : replay initialX0032 deduceX0032 = some signsX0032 := by
  decide +kernel

def assumptionsX0033 : List SFact := [Bracket.fact (6,7,9) false]

def initialX0033 : List SFact := assumptionsX0033 ++ signsX0031

def deduceX0033 : List Deduction :=
  [.plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true),
   .plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true)]

def signsX0033 : List SFact := (replay initialX0033 deduceX0033).getD []

theorem traceX0033_checked : replay initialX0033 deduceX0033 = some signsX0033 := by
  decide +kernel

def assumptionsX0034 : List SFact := [Bracket.fact (6,8,9) true]

def initialX0034 : List SFact := assumptionsX0034 ++ signsX0033

def deduceX0034 : List Deduction :=
  [.plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) false)]

def signsX0034 : List SFact := (replay initialX0034 deduceX0034).getD []

theorem traceX0034_checked : replay initialX0034 deduceX0034 = some signsX0034 := by
  decide +kernel

def assumptionsX0035 : List SFact := [Bracket.fact (6,8,9) false]

def initialX0035 : List SFact := assumptionsX0035 ++ signsX0033

def deduceX0035 : List Deduction :=
  [.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) true),
   .plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) true)]

def signsX0035 : List SFact := (replay initialX0035 deduceX0035).getD []

theorem traceX0035_checked : replay initialX0035 deduceX0035 = some signsX0035 := by
  decide +kernel

def assumptionsX0036 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialX0036 : List SFact := assumptionsX0036 ++ signsX0006

theorem conflictX0036 : Bracket.read (3,8,9) (signsX0006) = some false := by
  decide +kernel

def assumptionsX0037 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0037 : List SFact := assumptionsX0037 ++ signsX0006

theorem conflictX0037 : Bracket.read (3,8,9) (signsX0006) = some false := by
  decide +kernel

def assumptionsX0038 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0038 : List SFact := assumptionsX0038 ++ signsX0006

theorem conflictX0038 : Bracket.read (3,8,9) (signsX0006) = some false := by
  decide +kernel

def assumptionsX0039 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialX0039 : List SFact := assumptionsX0039 ++ startingSigns .right true

def deduceX0039 : List Deduction :=
  [.plucker ⟨2,0,4,1,6⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,5,1,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,2,4,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) true),
   .plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) true),
   .plucker ⟨4,2,5,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,3,5,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,3,5,8,9⟩ (Bracket.fact (4,8,9) true),
   .plucker ⟨5,0,3,4,9⟩ (Bracket.fact (5,0,9) true),
   .plucker ⟨5,2,3,4,9⟩ (Bracket.fact (5,2,9) true),
   .plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,2,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,2,3,1,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,2,3,7,9⟩ (Bracket.fact (6,7,9) true)]

def signsX0039 : List SFact := (replay initialX0039 deduceX0039).getD []

theorem traceX0039_checked : replay initialX0039 deduceX0039 = some signsX0039 := by
  decide +kernel

def assumptionsX0041 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialX0041 : List SFact := assumptionsX0041 ++ startingSigns .left false

def deduceX0041 : List Deduction :=
  [.plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,2,1,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,1,9⟩ (Bracket.fact (4,0,9) false),
   .plucker ⟨4,2,3,1,9⟩ (Bracket.fact (4,2,9) false),
   .plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) false),
   .plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) false),
   .plucker ⟨5,3,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,4,1,8,9⟩ (Bracket.fact (5,8,9) false),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,3,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨1,0,5,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨6,3,4,5,9⟩ (Bracket.fact (6,4,9) true),
   .plucker ⟨6,3,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,3,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨7,3,4,5,9⟩ (Bracket.fact (7,4,9) true)]

def signsX0041 : List SFact := (replay initialX0041 deduceX0041).getD []

theorem traceX0041_checked : replay initialX0041 deduceX0041 = some signsX0041 := by
  decide +kernel

def assumptionsX0040 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialX0040 : List SFact := assumptionsX0040 ++ startingSigns .left false

def deduceX0040 : List Deduction :=
  [.plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,2,1,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,1,9⟩ (Bracket.fact (4,0,9) false),
   .plucker ⟨4,2,3,1,9⟩ (Bracket.fact (4,2,9) false),
   .plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) false),
   .plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) false),
   .plucker ⟨5,3,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,4,1,8,9⟩ (Bracket.fact (5,8,9) false),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,3,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨1,0,5,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨6,3,4,5,9⟩ (Bracket.fact (6,4,9) true),
   .plucker ⟨6,3,4,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨7,3,4,5,9⟩ (Bracket.fact (7,4,9) true)]

def signsX0040 : List SFact := (replay initialX0040 deduceX0040).getD []

theorem traceX0040_checked : replay initialX0040 deduceX0040 = some signsX0040 := by
  decide +kernel

def assumptionsX0043 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) false]

def initialX0043 : List SFact := assumptionsX0043 ++ startingSigns .left false

def deduceX0043 : List Deduction :=
  [.plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,2,1,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,1,9⟩ (Bracket.fact (4,0,9) false),
   .plucker ⟨4,2,3,1,9⟩ (Bracket.fact (4,2,9) false),
   .plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) false),
   .plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) false),
   .plucker ⟨5,3,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,4,1,8,9⟩ (Bracket.fact (5,8,9) false),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,3,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨1,0,5,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨6,0,3,4,7⟩ (Bracket.fact (6,0,4) true),
   .plucker ⟨6,2,3,4,7⟩ (Bracket.fact (6,2,4) true),
   .plucker ⟨6,3,4,5,9⟩ (Bracket.fact (6,4,9) true),
   .plucker ⟨6,3,5,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨7,0,3,4,6⟩ (Bracket.fact (7,0,4) true),
   .plucker ⟨7,2,3,4,6⟩ (Bracket.fact (7,2,4) true),
   .plucker ⟨7,3,4,5,9⟩ (Bracket.fact (7,4,9) true)]

def signsX0043 : List SFact := (replay initialX0043 deduceX0043).getD []

theorem traceX0043_checked : replay initialX0043 deduceX0043 = some signsX0043 := by
  decide +kernel

def assumptionsX0042 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialX0042 : List SFact := assumptionsX0042 ++ startingSigns .left false

def deduceX0042 : List Deduction :=
  [.plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,2,1,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,1,9⟩ (Bracket.fact (4,0,9) false),
   .plucker ⟨4,2,3,1,9⟩ (Bracket.fact (4,2,9) false),
   .plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) false),
   .plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) false),
   .plucker ⟨5,3,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,4,1,8,9⟩ (Bracket.fact (5,8,9) false),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,3,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨1,0,5,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨6,0,3,4,7⟩ (Bracket.fact (6,0,4) true),
   .plucker ⟨6,0,3,5,7⟩ (Bracket.fact (6,0,5) true),
   .plucker ⟨6,2,3,4,7⟩ (Bracket.fact (6,2,4) true),
   .plucker ⟨6,2,3,5,7⟩ (Bracket.fact (6,2,5) true),
   .plucker ⟨6,3,4,5,9⟩ (Bracket.fact (6,4,9) true),
   .plucker ⟨7,0,3,4,6⟩ (Bracket.fact (7,0,4) true),
   .plucker ⟨7,0,3,5,6⟩ (Bracket.fact (7,0,5) true),
   .plucker ⟨7,2,3,4,6⟩ (Bracket.fact (7,2,4) true),
   .plucker ⟨7,2,3,5,6⟩ (Bracket.fact (7,2,5) true),
   .plucker ⟨7,3,4,5,9⟩ (Bracket.fact (7,4,9) true)]

def signsX0042 : List SFact := (replay initialX0042 deduceX0042).getD []

theorem traceX0042_checked : replay initialX0042 deduceX0042 = some signsX0042 := by
  decide +kernel

def assumptionsX0044 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialX0044 : List SFact := assumptionsX0044 ++ startingSigns .left true

def deduceX0044 : List Deduction :=
  [.plucker ⟨2,0,4,1,6⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,5,1,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,2,1,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,1,9⟩ (Bracket.fact (4,0,9) false),
   .plucker ⟨4,2,3,1,9⟩ (Bracket.fact (4,2,9) false),
   .plucker ⟨4,2,3,6,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) false),
   .plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) false),
   .plucker ⟨5,2,3,6,7⟩ (Bracket.fact (5,2,7) false),
   .plucker ⟨5,2,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,2,1,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,4,1,8,9⟩ (Bracket.fact (5,8,9) false),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,2,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨1,0,5,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,0,4) true),
   .plucker ⟨6,0,2,5,7⟩ (Bracket.fact (6,0,5) true),
   .plucker ⟨6,2,3,1,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,2,3,1,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,2,4,5,9⟩ (Bracket.fact (6,4,9) true),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,0,4) true),
   .plucker ⟨7,0,2,5,6⟩ (Bracket.fact (7,0,5) true),
   .plucker ⟨7,3,4,5,9⟩ (Bracket.fact (7,4,9) true)]

def signsX0044 : List SFact := (replay initialX0044 deduceX0044).getD []

theorem traceX0044_checked : replay initialX0044 deduceX0044 = some signsX0044 := by
  decide +kernel

def assumptionsX0045 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) true]

def initialX0045 : List SFact := assumptionsX0045 ++ startingSigns .left true

def deduceX0045 : List Deduction :=
  [.plucker ⟨2,0,4,1,6⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,5,1,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,2,1,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,1,9⟩ (Bracket.fact (4,0,9) false),
   .plucker ⟨4,2,3,1,9⟩ (Bracket.fact (4,2,9) false),
   .plucker ⟨4,2,3,6,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) false),
   .plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) false),
   .plucker ⟨5,2,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,4,1,8,9⟩ (Bracket.fact (5,8,9) false),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,2,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨1,0,5,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,0,4) true),
   .plucker ⟨6,2,3,1,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,2,3,1,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,2,4,5,9⟩ (Bracket.fact (6,4,9) true),
   .plucker ⟨6,2,5,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,0,4) true),
   .plucker ⟨7,3,4,5,9⟩ (Bracket.fact (7,4,9) true)]

def signsX0045 : List SFact := (replay initialX0045 deduceX0045).getD []

theorem traceX0045_checked : replay initialX0045 deduceX0045 = some signsX0045 := by
  decide +kernel

def assumptionsX0046 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialX0046 : List SFact := assumptionsX0046 ++ startingSigns .left true

def deduceX0046 : List Deduction :=
  [.plucker ⟨2,0,4,1,6⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,5,1,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,2,1,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,1,9⟩ (Bracket.fact (4,0,9) false),
   .plucker ⟨4,2,3,1,9⟩ (Bracket.fact (4,2,9) false),
   .plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) false),
   .plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) false),
   .plucker ⟨5,2,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,4,1,8,9⟩ (Bracket.fact (5,8,9) false),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,2,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨1,0,5,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨6,2,3,1,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,2,3,1,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,2,4,5,9⟩ (Bracket.fact (6,4,9) true),
   .plucker ⟨6,2,4,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,3,4,5,9⟩ (Bracket.fact (7,4,9) true)]

def signsX0046 : List SFact := (replay initialX0046 deduceX0046).getD []

theorem traceX0046_checked : replay initialX0046 deduceX0046 = some signsX0046 := by
  decide +kernel

def assumptionsX0047 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0047 : List SFact := assumptionsX0047 ++ signsX0046

theorem conflictX0047 : Bracket.read (1,8,9) (signsX0046) = some true := by
  decide +kernel

def assumptionsX0048 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0048 : List SFact := assumptionsX0048 ++ signsX0046

theorem conflictX0048 : Bracket.read (1,8,9) (signsX0046) = some true := by
  decide +kernel

def assumptionsX0049 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialX0049 : List SFact := assumptionsX0049 ++ signsX0046

theorem conflictX0049 : Bracket.read (1,8,9) (signsX0046) = some true := by
  decide +kernel

def assumptionsX0050 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialX0050 : List SFact := assumptionsX0050 ++ signsX0046

theorem conflictX0050 : Bracket.read (1,8,9) (signsX0046) = some true := by
  decide +kernel

def assumptionsX0051 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0051 : List SFact := assumptionsX0051 ++ signsX0046

theorem conflictX0051 : Bracket.read (1,8,9) (signsX0046) = some true := by
  decide +kernel

def assumptionsX0052 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialX0052 : List SFact := assumptionsX0052 ++ signsX0046

theorem conflictX0052 : Bracket.read (1,8,9) (signsX0046) = some true := by
  decide +kernel

def assumptionsX0053 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialX0053 : List SFact := assumptionsX0053 ++ signsX0046

def deduceX0053 : List Deduction :=
  [.plucker ⟨3,0,5,8,9⟩ (Bracket.fact (3,5,8) true)]

def signsX0053 : List SFact := (replay initialX0053 deduceX0053).getD []

theorem traceX0053_checked : replay initialX0053 deduceX0053 = some signsX0053 := by
  decide +kernel

def assumptionsX0054 : List SFact := [Bracket.fact (6,7,8) true]

def initialX0054 : List SFact := assumptionsX0054 ++ signsX0053

def deduceX0054 : List Deduction :=
  []

def signsX0054 : List SFact := (replay initialX0054 deduceX0054).getD []

theorem traceX0054_checked : replay initialX0054 deduceX0054 = some signsX0054 := by
  decide +kernel

def assumptionsX0055 : List SFact := [Bracket.fact (6,8,9) true]

def initialX0055 : List SFact := assumptionsX0055 ++ signsX0054

def deduceX0055 : List Deduction :=
  []

def signsX0055 : List SFact := (replay initialX0055 deduceX0055).getD []

theorem traceX0055_checked : replay initialX0055 deduceX0055 = some signsX0055 := by
  decide +kernel

def assumptionsX0056 : List SFact := [Bracket.fact (7,8,9) true]

def initialX0056 : List SFact := assumptionsX0056 ++ signsX0055

def deduceX0056 : List Deduction :=
  []

def signsX0056 : List SFact := (replay initialX0056 deduceX0056).getD []

theorem traceX0056_checked : replay initialX0056 deduceX0056 = some signsX0056 := by
  decide +kernel

def assumptionsX0057 : List SFact := [Bracket.fact (7,8,9) false]

def initialX0057 : List SFact := assumptionsX0057 ++ signsX0055

def deduceX0057 : List Deduction :=
  [.plucker ⟨7,3,4,8,9⟩ (Bracket.fact (7,4,8) true),
   .plucker ⟨7,3,5,8,9⟩ (Bracket.fact (7,5,8) true)]

def signsX0057 : List SFact := (replay initialX0057 deduceX0057).getD []

theorem traceX0057_checked : replay initialX0057 deduceX0057 = some signsX0057 := by
  decide +kernel

def assumptionsX0058 : List SFact := [Bracket.fact (6,8,9) false]

def initialX0058 : List SFact := assumptionsX0058 ++ signsX0054

def deduceX0058 : List Deduction :=
  [.plucker ⟨6,2,4,8,9⟩ (Bracket.fact (6,4,8) true),
   .plucker ⟨6,2,5,8,9⟩ (Bracket.fact (6,5,8) true),
   .plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true),
   .plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true),
   .plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) true),
   .plucker ⟨8,3,4,6,7⟩ (Bracket.fact (8,4,7) false),
   .plucker ⟨8,3,5,6,7⟩ (Bracket.fact (8,5,7) false),
   .plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) true)]

def signsX0058 : List SFact := (replay initialX0058 deduceX0058).getD []

theorem traceX0058_checked : replay initialX0058 deduceX0058 = some signsX0058 := by
  decide +kernel

def assumptionsX0059 : List SFact := [Bracket.fact (6,7,8) false]

def initialX0059 : List SFact := assumptionsX0059 ++ signsX0053

def deduceX0059 : List Deduction :=
  [.plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,2,4,7,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,2,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,2,5,7,8⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨7,0,3,6,8⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,2,3,6,8⟩ (Bracket.fact (7,2,8) true),
   .plucker ⟨7,3,4,6,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,3,4,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,3,5,6,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨8,3,4,1,6⟩ (Bracket.fact (8,4,1) true)]

def signsX0059 : List SFact := (replay initialX0059 deduceX0059).getD []

theorem traceX0059_checked : replay initialX0059 deduceX0059 = some signsX0059 := by
  decide +kernel

def assumptionsX0060 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0060 : List SFact := assumptionsX0060 ++ signsX0046

theorem conflictX0060 : Bracket.read (5,8,9) (signsX0046) = some false := by
  decide +kernel

def assumptionsX0061 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialX0061 : List SFact := assumptionsX0061 ++ signsX0046

theorem conflictX0061 : Bracket.read (5,8,9) (signsX0046) = some false := by
  decide +kernel

def assumptionsX0062 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialX0062 : List SFact := assumptionsX0062 ++ signsX0046

def deduceX0062 : List Deduction :=
  [.plucker ⟨8,0,3,1,9⟩ (Bracket.fact (8,0,9) false),
   .plucker ⟨8,2,3,1,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,2,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) false)]

def signsX0062 : List SFact := (replay initialX0062 deduceX0062).getD []

theorem traceX0062_checked : replay initialX0062 deduceX0062 = some signsX0062 := by
  decide +kernel

def assumptionsX0063 : List SFact := [Bracket.fact (6,7,8) true]

def initialX0063 : List SFact := assumptionsX0063 ++ signsX0062

def deduceX0063 : List Deduction :=
  []

def signsX0063 : List SFact := (replay initialX0063 deduceX0063).getD []

theorem traceX0063_checked : replay initialX0063 deduceX0063 = some signsX0063 := by
  decide +kernel

def assumptionsX0064 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialX0064 : List SFact := assumptionsX0064 ++ signsX0063

def deduceX0064 : List Deduction :=
  [.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) true)]

def signsX0064 : List SFact := (replay initialX0064 deduceX0064).getD []

theorem traceX0064_checked : replay initialX0064 deduceX0064 = some signsX0064 := by
  decide +kernel

def assumptionsX0065 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialX0065 : List SFact := assumptionsX0065 ++ signsX0064

def deduceX0065 : List Deduction :=
  []

def signsX0065 : List SFact := (replay initialX0065 deduceX0065).getD []

theorem traceX0065_checked : replay initialX0065 deduceX0065 = some signsX0065 := by
  decide +kernel

def assumptionsX0066 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialX0066 : List SFact := assumptionsX0066 ++ signsX0065

def deduceX0066 : List Deduction :=
  [.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true),
   .plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true),
   .plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false),
   .plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false),
   .plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false),
   .via ⟨0,3,8,7,4,0⟩,
   .via ⟨0,3,4,7,5,0⟩]

def signsX0066 : List SFact := (replay initialX0066 deduceX0066).getD []

theorem traceX0066_checked : replay initialX0066 deduceX0066 = some signsX0066 := by
  decide +kernel

def assumptionsX0067 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0067 : List SFact := assumptionsX0067 ++ signsX0065

def deduceX0067 : List Deduction :=
  [.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true),
   .plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false),
   .plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false),
   .via ⟨0,3,8,7,5,0⟩]

def signsX0067 : List SFact := (replay initialX0067 deduceX0067).getD []

theorem traceX0067_checked : replay initialX0067 deduceX0067 = some signsX0067 := by
  decide +kernel

def assumptionsX0068 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialX0068 : List SFact := assumptionsX0068 ++ signsX0065

def deduceX0068 : List Deduction :=
  [.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true),
   .plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) false),
   .plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false),
   .plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false)]

def signsX0068 : List SFact := (replay initialX0068 deduceX0068).getD []

theorem traceX0068_checked : replay initialX0068 deduceX0068 = some signsX0068 := by
  decide +kernel

def assumptionsX0069 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialX0069 : List SFact := assumptionsX0069 ++ signsX0065

def deduceX0069 : List Deduction :=
  [.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)]

def signsX0069 : List SFact := (replay initialX0069 deduceX0069).getD []

theorem traceX0069_checked : replay initialX0069 deduceX0069 = some signsX0069 := by
  decide +kernel

def assumptionsX0070 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialX0070 : List SFact := assumptionsX0070 ++ signsX0069

def deduceX0070 : List Deduction :=
  [.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false),
   .plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) false),
   .plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false),
   .plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false),
   .plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false),
   .plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) false),
   .plucker ⟨8,2,4,5,1⟩ (Bracket.fact (8,2,5) false)]

def signsX0070 : List SFact := (replay initialX0070 deduceX0070).getD []

theorem traceX0070_checked : replay initialX0070 deduceX0070 = some signsX0070 := by
  decide +kernel

def assumptionsX0071 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0071 : List SFact := assumptionsX0071 ++ signsX0069

def deduceX0071 : List Deduction :=
  [.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false),
   .plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false),
   .plucker ⟨8,0,5,1,7⟩ (Bracket.fact (8,0,5) false),
   .plucker ⟨8,2,5,1,7⟩ (Bracket.fact (8,2,5) false)]

def signsX0071 : List SFact := (replay initialX0071 deduceX0071).getD []

theorem traceX0071_checked : replay initialX0071 deduceX0071 = some signsX0071 := by
  decide +kernel

def assumptionsX0072 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialX0072 : List SFact := assumptionsX0072 ++ signsX0069

def deduceX0072 : List Deduction :=
  [.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false)]

def signsX0072 : List SFact := (replay initialX0072 deduceX0072).getD []

theorem traceX0072_checked : replay initialX0072 deduceX0072 = some signsX0072 := by
  decide +kernel

def assumptionsX0073 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialX0073 : List SFact := assumptionsX0073 ++ signsX0069

def deduceX0073 : List Deduction :=
  [.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false),
   .plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false),
   .plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)]

def signsX0073 : List SFact := (replay initialX0073 deduceX0073).getD []

theorem traceX0073_checked : replay initialX0073 deduceX0073 = some signsX0073 := by
  decide +kernel

def assumptionsX0074 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0074 : List SFact := assumptionsX0074 ++ signsX0069

def deduceX0074 : List Deduction :=
  [.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false),
   .plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true),
   .plucker ⟨8,0,5,1,7⟩ (Bracket.fact (8,0,5) false),
   .plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)]

def signsX0074 : List SFact := (replay initialX0074 deduceX0074).getD []

theorem traceX0074_checked : replay initialX0074 deduceX0074 = some signsX0074 := by
  decide +kernel

def assumptionsX0075 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialX0075 : List SFact := assumptionsX0075 ++ signsX0069

def deduceX0075 : List Deduction :=
  [.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false),
   .plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true),
   .plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true),
   .plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true),
   .plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true)]

def signsX0075 : List SFact := (replay initialX0075 deduceX0075).getD []

theorem traceX0075_checked : replay initialX0075 deduceX0075 = some signsX0075 := by
  decide +kernel

def assumptionsX0076 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialX0076 : List SFact := assumptionsX0076 ++ signsX0069

def deduceX0076 : List Deduction :=
  []

def signsX0076 : List SFact := (replay initialX0076 deduceX0076).getD []

theorem traceX0076_checked : replay initialX0076 deduceX0076 = some signsX0076 := by
  decide +kernel

def assumptionsX0077 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0077 : List SFact := assumptionsX0077 ++ signsX0069

def deduceX0077 : List Deduction :=
  [.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true),
   .plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true),
   .plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true),
   .plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true),
   .via ⟨0,7,1,6,0,4⟩]

def signsX0077 : List SFact := (replay initialX0077 deduceX0077).getD []

theorem traceX0077_checked : replay initialX0077 deduceX0077 = some signsX0077 := by
  decide +kernel

def assumptionsX0078 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialX0078 : List SFact := assumptionsX0078 ++ signsX0069

def deduceX0078 : List Deduction :=
  [.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true),
   .plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) true),
   .plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true),
   .plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true),
   .plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true),
   .plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) true),
   .plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true),
   .plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true),
   .via ⟨0,7,1,6,0,4⟩,
   .via ⟨0,7,1,6,0,5⟩]

def signsX0078 : List SFact := (replay initialX0078 deduceX0078).getD []

theorem traceX0078_checked : replay initialX0078 deduceX0078 = some signsX0078 := by
  decide +kernel

def assumptionsX0079 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0079 : List SFact := assumptionsX0079 ++ signsX0065

def deduceX0079 : List Deduction :=
  [.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) true),
   .plucker ⟨8,0,2,4,6⟩ (Bracket.fact (8,0,4) true)]

def signsX0079 : List SFact := (replay initialX0079 deduceX0079).getD []

theorem traceX0079_checked : replay initialX0079 deduceX0079 = some signsX0079 := by
  decide +kernel

def assumptionsX0080 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0080 : List SFact := assumptionsX0080 ++ signsX0079

def deduceX0080 : List Deduction :=
  [.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false),
   .plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false),
   .plucker ⟨8,0,4,5,7⟩ (Bracket.fact (8,0,5) false),
   .plucker ⟨8,2,4,5,7⟩ (Bracket.fact (8,2,5) false)]

def signsX0080 : List SFact := (replay initialX0080 deduceX0080).getD []

theorem traceX0080_checked : replay initialX0080 deduceX0080 = some signsX0080 := by
  decide +kernel

def assumptionsX0081 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialX0081 : List SFact := assumptionsX0081 ++ signsX0079

def deduceX0081 : List Deduction :=
  [.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false)]

def signsX0081 : List SFact := (replay initialX0081 deduceX0081).getD []

theorem traceX0081_checked : replay initialX0081 deduceX0081 = some signsX0081 := by
  decide +kernel

def assumptionsX0082 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0082 : List SFact := assumptionsX0082 ++ signsX0079

def deduceX0082 : List Deduction :=
  [.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false),
   .plucker ⟨8,0,4,5,7⟩ (Bracket.fact (8,0,5) false)]

def signsX0082 : List SFact := (replay initialX0082 deduceX0082).getD []

theorem traceX0082_checked : replay initialX0082 deduceX0082 = some signsX0082 := by
  decide +kernel

def assumptionsX0083 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialX0083 : List SFact := assumptionsX0083 ++ signsX0079

def deduceX0083 : List Deduction :=
  [.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false),
   .plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true),
   .plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true)]

def signsX0083 : List SFact := (replay initialX0083 deduceX0083).getD []

theorem traceX0083_checked : replay initialX0083 deduceX0083 = some signsX0083 := by
  decide +kernel

def assumptionsX0084 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0084 : List SFact := assumptionsX0084 ++ signsX0079

def deduceX0084 : List Deduction :=
  [.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)]

def signsX0084 : List SFact := (replay initialX0084 deduceX0084).getD []

theorem traceX0084_checked : replay initialX0084 deduceX0084 = some signsX0084 := by
  decide +kernel

def assumptionsX0085 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialX0085 : List SFact := assumptionsX0085 ++ signsX0079

def deduceX0085 : List Deduction :=
  [.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false),
   .plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) true),
   .plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true),
   .plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) true),
   .plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true),
   .via ⟨0,7,1,6,0,5⟩]

def signsX0085 : List SFact := (replay initialX0085 deduceX0085).getD []

theorem traceX0085_checked : replay initialX0085 deduceX0085 = some signsX0085 := by
  decide +kernel

def assumptionsX0086 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialX0086 : List SFact := assumptionsX0086 ++ signsX0065

def deduceX0086 : List Deduction :=
  [.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) false),
   .plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false),
   .plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) true),
   .plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) true),
   .plucker ⟨8,0,2,4,6⟩ (Bracket.fact (8,0,4) true),
   .plucker ⟨8,0,2,5,6⟩ (Bracket.fact (8,0,5) true)]

def signsX0086 : List SFact := (replay initialX0086 deduceX0086).getD []

theorem traceX0086_checked : replay initialX0086 deduceX0086 = some signsX0086 := by
  decide +kernel

def assumptionsX0087 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialX0087 : List SFact := assumptionsX0087 ++ signsX0064

def deduceX0087 : List Deduction :=
  [.plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) true),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) false)]

def signsX0087 : List SFact := (replay initialX0087 deduceX0087).getD []

theorem traceX0087_checked : replay initialX0087 deduceX0087 = some signsX0087 := by
  decide +kernel

def assumptionsX0088 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialX0088 : List SFact := assumptionsX0088 ++ signsX0063

def deduceX0088 : List Deduction :=
  [.plucker ⟨0,2,4,6,9⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨0,2,5,6,9⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨0,2,6,8,9⟩ (Bracket.fact (0,6,8) false)]

def signsX0088 : List SFact := (replay initialX0088 deduceX0088).getD []

theorem traceX0088_checked : replay initialX0088 deduceX0088 = some signsX0088 := by
  decide +kernel

def assumptionsX0089 : List SFact := [Bracket.fact (6,7,8) false]

def initialX0089 : List SFact := assumptionsX0089 ++ signsX0062

def deduceX0089 : List Deduction :=
  [.plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,2,4,7,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,2,5,7,8⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨7,0,3,6,8⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,2,3,6,8⟩ (Bracket.fact (7,2,8) true),
   .plucker ⟨7,3,4,6,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,3,5,6,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨8,3,4,1,6⟩ (Bracket.fact (8,4,1) true)]

def signsX0089 : List SFact := (replay initialX0089 deduceX0089).getD []

theorem traceX0089_checked : replay initialX0089 deduceX0089 = some signsX0089 := by
  decide +kernel

def assumptionsX0090 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0090 : List SFact := assumptionsX0090 ++ signsX0046

theorem conflictX0090 : Bracket.read (5,8,9) (signsX0046) = some false := by
  decide +kernel

def assumptionsX0091 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0091 : List SFact := assumptionsX0091 ++ signsX0046

def deduceX0091 : List Deduction :=
  [.plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,0,8) false),
   .plucker ⟨4,0,1,8,9⟩ (Bracket.fact (4,1,8) false),
   .plucker ⟨4,2,3,1,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨4,2,1,6,8⟩ (Bracket.fact (4,6,8) false),
   .plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨6,2,4,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨8,0,3,1,9⟩ (Bracket.fact (8,0,9) false),
   .plucker ⟨8,2,3,1,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,2,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) false)]

def signsX0091 : List SFact := (replay initialX0091 deduceX0091).getD []

theorem traceX0091_checked : replay initialX0091 deduceX0091 = some signsX0091 := by
  decide +kernel

def assumptionsX0092 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialX0092 : List SFact := assumptionsX0092 ++ signsX0091

def deduceX0092 : List Deduction :=
  [.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) true)]

def signsX0092 : List SFact := (replay initialX0092 deduceX0092).getD []

theorem traceX0092_checked : replay initialX0092 deduceX0092 = some signsX0092 := by
  decide +kernel

def assumptionsX0093 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialX0093 : List SFact := assumptionsX0093 ++ signsX0092

def deduceX0093 : List Deduction :=
  []

def signsX0093 : List SFact := (replay initialX0093 deduceX0093).getD []

theorem traceX0093_checked : replay initialX0093 deduceX0093 = some signsX0093 := by
  decide +kernel

def assumptionsX0094 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0094 : List SFact := assumptionsX0094 ++ signsX0093

def deduceX0094 : List Deduction :=
  [.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true),
   .plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false),
   .plucker ⟨8,0,4,5,6⟩ (Bracket.fact (8,0,5) false),
   .via ⟨0,3,8,7,5,0⟩]

def signsX0094 : List SFact := (replay initialX0094 deduceX0094).getD []

theorem traceX0094_checked : replay initialX0094 deduceX0094 = some signsX0094 := by
  decide +kernel

def assumptionsX0095 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialX0095 : List SFact := assumptionsX0095 ++ signsX0093

def deduceX0095 : List Deduction :=
  [.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true),
   .plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) false),
   .plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false),
   .plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false)]

def signsX0095 : List SFact := (replay initialX0095 deduceX0095).getD []

theorem traceX0095_checked : replay initialX0095 deduceX0095 = some signsX0095 := by
  decide +kernel

def assumptionsX0096 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0096 : List SFact := assumptionsX0096 ++ signsX0093

def deduceX0096 : List Deduction :=
  [.plucker ⟨0,2,4,6,8⟩ (Bracket.fact (0,4,6) true)]

def signsX0096 : List SFact := (replay initialX0096 deduceX0096).getD []

theorem traceX0096_checked : replay initialX0096 deduceX0096 = some signsX0096 := by
  decide +kernel

def assumptionsX0097 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0097 : List SFact := assumptionsX0097 ++ signsX0096

def deduceX0097 : List Deduction :=
  [.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false),
   .plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false),
   .plucker ⟨8,0,4,5,7⟩ (Bracket.fact (8,0,5) false),
   .plucker ⟨8,2,4,5,7⟩ (Bracket.fact (8,2,5) false)]

def signsX0097 : List SFact := (replay initialX0097 deduceX0097).getD []

theorem traceX0097_checked : replay initialX0097 deduceX0097 = some signsX0097 := by
  decide +kernel

def assumptionsX0098 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialX0098 : List SFact := assumptionsX0098 ++ signsX0096

def deduceX0098 : List Deduction :=
  [.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false)]

def signsX0098 : List SFact := (replay initialX0098 deduceX0098).getD []

theorem traceX0098_checked : replay initialX0098 deduceX0098 = some signsX0098 := by
  decide +kernel

def assumptionsX0099 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0099 : List SFact := assumptionsX0099 ++ signsX0096

def deduceX0099 : List Deduction :=
  [.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false),
   .plucker ⟨8,0,4,5,7⟩ (Bracket.fact (8,0,5) false)]

def signsX0099 : List SFact := (replay initialX0099 deduceX0099).getD []

theorem traceX0099_checked : replay initialX0099 deduceX0099 = some signsX0099 := by
  decide +kernel

def assumptionsX0100 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialX0100 : List SFact := assumptionsX0100 ++ signsX0096

def deduceX0100 : List Deduction :=
  [.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false),
   .plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true),
   .plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true)]

def signsX0100 : List SFact := (replay initialX0100 deduceX0100).getD []

theorem traceX0100_checked : replay initialX0100 deduceX0100 = some signsX0100 := by
  decide +kernel

def assumptionsX0101 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0101 : List SFact := assumptionsX0101 ++ signsX0096

def deduceX0101 : List Deduction :=
  [.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)]

def signsX0101 : List SFact := (replay initialX0101 deduceX0101).getD []

theorem traceX0101_checked : replay initialX0101 deduceX0101 = some signsX0101 := by
  decide +kernel

def assumptionsX0102 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialX0102 : List SFact := assumptionsX0102 ++ signsX0096

def deduceX0102 : List Deduction :=
  [.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false),
   .plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) true),
   .plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true),
   .plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) true),
   .plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true),
   .via ⟨0,7,1,6,0,5⟩]

def signsX0102 : List SFact := (replay initialX0102 deduceX0102).getD []

theorem traceX0102_checked : replay initialX0102 deduceX0102 = some signsX0102 := by
  decide +kernel

def assumptionsX0103 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialX0103 : List SFact := assumptionsX0103 ++ signsX0093

def deduceX0103 : List Deduction :=
  [.plucker ⟨0,2,4,6,8⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) false),
   .plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false),
   .plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) true),
   .plucker ⟨8,0,2,5,6⟩ (Bracket.fact (8,0,5) true)]

def signsX0103 : List SFact := (replay initialX0103 deduceX0103).getD []

theorem traceX0103_checked : replay initialX0103 deduceX0103 = some signsX0103 := by
  decide +kernel

def assumptionsX0104 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialX0104 : List SFact := assumptionsX0104 ++ signsX0092

def deduceX0104 : List Deduction :=
  [.plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) true),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) false)]

def signsX0104 : List SFact := (replay initialX0104 deduceX0104).getD []

theorem traceX0104_checked : replay initialX0104 deduceX0104 = some signsX0104 := by
  decide +kernel

def assumptionsX0105 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialX0105 : List SFact := assumptionsX0105 ++ signsX0091

def deduceX0105 : List Deduction :=
  [.plucker ⟨0,2,4,6,9⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨0,2,5,6,9⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨0,2,6,8,9⟩ (Bracket.fact (0,6,8) false)]

def signsX0105 : List SFact := (replay initialX0105 deduceX0105).getD []

theorem traceX0105_checked : replay initialX0105 deduceX0105 = some signsX0105 := by
  decide +kernel

def assumptionsX0106 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialX0106 : List SFact := assumptionsX0106 ++ startingSigns .left true

def deduceX0106 : List Deduction :=
  [.plucker ⟨2,0,4,1,6⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,5,1,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,2,1,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,1,9⟩ (Bracket.fact (4,0,9) false),
   .plucker ⟨4,2,3,1,9⟩ (Bracket.fact (4,2,9) false),
   .plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) false),
   .plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) false),
   .plucker ⟨5,2,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,4,1,8,9⟩ (Bracket.fact (5,8,9) false),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,2,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨1,0,5,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨6,2,3,1,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,2,3,1,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,2,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,2,4,5,9⟩ (Bracket.fact (6,4,9) true),
   .plucker ⟨7,3,4,5,9⟩ (Bracket.fact (7,4,9) true)]

def signsX0106 : List SFact := (replay initialX0106 deduceX0106).getD []

theorem traceX0106_checked : replay initialX0106 deduceX0106 = some signsX0106 := by
  decide +kernel

end Heilbronn.Ten.SixBoundary.TwoLowerSide
