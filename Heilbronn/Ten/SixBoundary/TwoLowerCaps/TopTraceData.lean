module

public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.LineCut

/-! The 41 nodes of the same-top-cap orientation tree. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Cover SignTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def assumptionsX0000 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false, Bracket.fact (1,8,9) false]

def initialX0000 : List SFact := assumptionsX0000 ++ startingSigns .topTop false

def deductionsX0000 : List TopDeduction :=
  [.basic (.plucker ⟨3,0,2,5,8⟩ (Bracket.fact (3,0,8) false)),
   .basic (.plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,0,9) false)),
   .basic (.plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true)),
   .basic (.plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true)),
   .basic (.plucker ⟨4,0,3,5,8⟩ (Bracket.fact (4,0,8) false)),
   .basic (.plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,5,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,5,6,8⟩ (Bracket.fact (4,6,8) false)),
   .basic (.plucker ⟨4,3,5,6,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨4,3,5,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨4,3,5,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,0,3,1,8⟩ (Bracket.fact (5,0,8) true)),
   .basic (.plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨5,2,3,1,8⟩ (Bracket.fact (5,2,8) true)),
   .basic (.plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) true)),
   .basic (.plucker ⟨5,3,1,6,8⟩ (Bracket.fact (5,6,8) true)),
   .basic (.plucker ⟨5,3,1,6,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,3,1,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true)),
   .basic (.plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true)),
   .basic (.plucker ⟨1,0,3,4,6⟩ (Bracket.fact (1,4,6) false)),
   .basic (.plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false)),
   .basic (.plucker ⟨6,3,5,7,8⟩ (Bracket.fact (6,7,8) false)),
   .basic (.plucker ⟨6,3,5,7,9⟩ (Bracket.fact (6,7,9) false))]

def signsX0000 : List SFact := (topReplay initialX0000 deductionsX0000).getD []

theorem traceX0000_checked : topReplay initialX0000 deductionsX0000 = some signsX0000 := by
  decide +kernel

def assumptionsX0001 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) true, Bracket.fact (2,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0001 : List SFact := assumptionsX0001 ++ signsX0000

def deductionsX0001 : List TopDeduction := []

def signsX0001 : List SFact := (topReplay initialX0001 deductionsX0001).getD []

theorem traceX0001_checked : topReplay initialX0001 deductionsX0001 = some signsX0001 := by
  decide +kernel

def assumptionsX0002 : List SFact := [Bracket.fact (6,8,9) true]

def initialX0002 : List SFact := assumptionsX0002 ++ signsX0001

def deductionsX0002 : List TopDeduction := []

def signsX0002 : List SFact := (topReplay initialX0002 deductionsX0002).getD []

theorem traceX0002_checked : topReplay initialX0002 deductionsX0002 = some signsX0002 := by
  decide +kernel

def assumptionsX0003 : List SFact := [Bracket.fact (7,8,9) true]

def initialX0003 : List SFact := assumptionsX0003 ++ signsX0002

def deductionsX0003 : List TopDeduction := []

def signsX0003 : List SFact := (topReplay initialX0003 deductionsX0003).getD []

theorem traceX0003_checked : topReplay initialX0003 deductionsX0003 = some signsX0003 := by
  decide +kernel

def assumptionsX0004 : List SFact := [Bracket.fact (7,8,9) false]

def initialX0004 : List SFact := assumptionsX0004 ++ signsX0002

def deductionsX0004 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,7) false)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,7) false)),
   .basic (.plucker ⟨9,0,3,7,8⟩ (Bracket.fact (9,0,7) false)),
   .basic (.plucker ⟨9,2,3,7,8⟩ (Bracket.fact (9,2,7) false)),
   .cut ⟨0,4,3,7,8,false⟩,
   .basic (.via ⟨0,4,1,7,2,4⟩)]

def signsX0004 : List SFact := (topReplay initialX0004 deductionsX0004).getD []

theorem traceX0004_checked : topReplay initialX0004 deductionsX0004 = some signsX0004 := by
  decide +kernel

def assumptionsX0005 : List SFact := [Bracket.fact (6,8,9) false]

def initialX0005 : List SFact := assumptionsX0005 ++ signsX0001

def deductionsX0005 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,6) false)),
   .basic (.plucker ⟨8,0,4,6,7⟩ (Bracket.fact (8,0,7) false)),
   .basic (.plucker ⟨8,0,6,7,9⟩ (Bracket.fact (8,7,9) true)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,6) false)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,7) false)),
   .basic (.plucker ⟨9,0,3,6,8⟩ (Bracket.fact (9,0,6) false)),
   .basic (.plucker ⟨9,0,3,7,8⟩ (Bracket.fact (9,0,7) false)),
   .basic (.plucker ⟨9,2,3,6,8⟩ (Bracket.fact (9,2,6) false)),
   .basic (.plucker ⟨9,2,3,7,8⟩ (Bracket.fact (9,2,7) false)),
   .cut ⟨0,4,3,6,8,false⟩,
   .cut ⟨0,4,3,7,8,false⟩,
   .basic (.via ⟨0,4,1,6,2,4⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩)]

def signsX0005 : List SFact := (topReplay initialX0005 deductionsX0005).getD []

theorem traceX0005_checked : topReplay initialX0005 deductionsX0005 = some signsX0005 := by
  decide +kernel

def assumptionsX0006 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0006 : List SFact := assumptionsX0006 ++ signsX0000

def deductionsX0006 : List TopDeduction := []

def signsX0006 : List SFact := (topReplay initialX0006 deductionsX0006).getD []

theorem traceX0006_checked : topReplay initialX0006 deductionsX0006 = some signsX0006 := by
  decide +kernel

def assumptionsX0007 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0007 : List SFact := assumptionsX0007 ++ signsX0000

def deductionsX0007 : List TopDeduction := []

def signsX0007 : List SFact := (topReplay initialX0007 deductionsX0007).getD []

theorem traceX0007_checked : topReplay initialX0007 deductionsX0007 = some signsX0007 := by
  decide +kernel

def assumptionsX0008 : List SFact := [Bracket.fact (6,8,9) true]

def initialX0008 : List SFact := assumptionsX0008 ++ signsX0007

def deductionsX0008 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,6) true)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,6) true)),
   .basic (.plucker ⟨9,0,3,6,8⟩ (Bracket.fact (9,0,6) true)),
   .basic (.plucker ⟨9,2,3,6,8⟩ (Bracket.fact (9,2,6) true)),
   .cut ⟨5,2,1,6,8,true⟩,
   .basic (.via ⟨0,3,8,6,5,0⟩)]

def signsX0008 : List SFact := (topReplay initialX0008 deductionsX0008).getD []

theorem traceX0008_checked : topReplay initialX0008 deductionsX0008 = some signsX0008 := by
  decide +kernel

def assumptionsX0009 : List SFact := [Bracket.fact (7,8,9) true]

def initialX0009 : List SFact := assumptionsX0009 ++ signsX0008

def deductionsX0009 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,7) true)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,7) true)),
   .basic (.plucker ⟨9,0,3,7,8⟩ (Bracket.fact (9,0,7) true)),
   .basic (.plucker ⟨9,2,3,7,8⟩ (Bracket.fact (9,2,7) true)),
   .cut ⟨5,2,1,7,8,true⟩,
   .basic (.via ⟨0,3,8,7,5,0⟩)]

def signsX0009 : List SFact := (topReplay initialX0009 deductionsX0009).getD []

theorem traceX0009_checked : topReplay initialX0009 deductionsX0009 = some signsX0009 := by
  decide +kernel

def assumptionsX0010 : List SFact := [Bracket.fact (7,8,9) false]

def initialX0010 : List SFact := assumptionsX0010 ++ signsX0008

def deductionsX0010 : List TopDeduction := []

def signsX0010 : List SFact := (topReplay initialX0010 deductionsX0010).getD []

theorem traceX0010_checked : topReplay initialX0010 deductionsX0010 = some signsX0010 := by
  decide +kernel

def assumptionsX0011 : List SFact := [Bracket.fact (6,8,9) false]

def initialX0011 : List SFact := assumptionsX0011 ++ signsX0007

def deductionsX0011 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) true))]

def signsX0011 : List SFact := (topReplay initialX0011 deductionsX0011).getD []

theorem traceX0011_checked : topReplay initialX0011 deductionsX0011 = some signsX0011 := by
  decide +kernel

def assumptionsX0012 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0012 : List SFact := assumptionsX0012 ++ signsX0000

def deductionsX0012 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,7,9) true))]

def signsX0012 : List SFact := (topReplay initialX0012 deductionsX0012).getD []

theorem traceX0012_checked : topReplay initialX0012 deductionsX0012 = some signsX0012 := by
  decide +kernel

def assumptionsX0013 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0013 : List SFact := assumptionsX0013 ++ signsX0000

def deductionsX0013 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,1,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) true))]

def signsX0013 : List SFact := (topReplay initialX0013 deductionsX0013).getD []

theorem traceX0013_checked : topReplay initialX0013 deductionsX0013 = some signsX0013 := by
  decide +kernel

def assumptionsX0014 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false, Bracket.fact (1,8,9) false]

def initialX0014 : List SFact := assumptionsX0014 ++ startingSigns .topTop false

def deductionsX0014 : List TopDeduction :=
  [.basic (.plucker ⟨3,0,2,5,8⟩ (Bracket.fact (3,0,8) false)),
   .basic (.plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,0,9) false)),
   .basic (.plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true)),
   .basic (.plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true)),
   .basic (.plucker ⟨4,0,3,5,8⟩ (Bracket.fact (4,0,8) false)),
   .basic (.plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,5,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,5,6,8⟩ (Bracket.fact (4,6,8) false)),
   .basic (.plucker ⟨4,3,5,6,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨4,3,5,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨4,3,5,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,0,3,1,8⟩ (Bracket.fact (5,0,8) true)),
   .basic (.plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨5,2,3,1,8⟩ (Bracket.fact (5,2,8) true)),
   .basic (.plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) true)),
   .basic (.plucker ⟨5,3,1,6,8⟩ (Bracket.fact (5,6,8) true)),
   .basic (.plucker ⟨5,3,1,6,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,3,1,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true)),
   .basic (.plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true)),
   .basic (.plucker ⟨1,0,3,4,6⟩ (Bracket.fact (1,4,6) false)),
   .basic (.plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false)),
   .basic (.plucker ⟨6,3,4,7,8⟩ (Bracket.fact (6,7,8) false)),
   .basic (.plucker ⟨6,3,4,7,9⟩ (Bracket.fact (6,7,9) false))]

def signsX0014 : List SFact := (topReplay initialX0014 deductionsX0014).getD []

theorem traceX0014_checked : topReplay initialX0014 deductionsX0014 = some signsX0014 := by
  decide +kernel

def assumptionsX0015 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) true, Bracket.fact (2,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0015 : List SFact := assumptionsX0015 ++ signsX0014

def deductionsX0015 : List TopDeduction := []

def signsX0015 : List SFact := (topReplay initialX0015 deductionsX0015).getD []

theorem traceX0015_checked : topReplay initialX0015 deductionsX0015 = some signsX0015 := by
  decide +kernel

def assumptionsX0016 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0016 : List SFact := assumptionsX0016 ++ signsX0014

def deductionsX0016 : List TopDeduction := []

def signsX0016 : List SFact := (topReplay initialX0016 deductionsX0016).getD []

theorem traceX0016_checked : topReplay initialX0016 deductionsX0016 = some signsX0016 := by
  decide +kernel

def assumptionsX0017 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0017 : List SFact := assumptionsX0017 ++ signsX0014

def deductionsX0017 : List TopDeduction := []

def signsX0017 : List SFact := (topReplay initialX0017 deductionsX0017).getD []

theorem traceX0017_checked : topReplay initialX0017 deductionsX0017 = some signsX0017 := by
  decide +kernel

def assumptionsX0018 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0018 : List SFact := assumptionsX0018 ++ signsX0014

def deductionsX0018 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,7,9) true))]

def signsX0018 : List SFact := (topReplay initialX0018 deductionsX0018).getD []

theorem traceX0018_checked : topReplay initialX0018 deductionsX0018 = some signsX0018 := by
  decide +kernel

def assumptionsX0019 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0019 : List SFact := assumptionsX0019 ++ signsX0014

def deductionsX0019 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,1,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) true))]

def signsX0019 : List SFact := (topReplay initialX0019 deductionsX0019).getD []

theorem traceX0019_checked : topReplay initialX0019 deductionsX0019 = some signsX0019 := by
  decide +kernel

def assumptionsX0020 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) false, Bracket.fact (1,8,9) false]

def initialX0020 : List SFact := assumptionsX0020 ++ startingSigns .topTop false

def deductionsX0020 : List TopDeduction :=
  [.basic (.plucker ⟨3,0,2,5,8⟩ (Bracket.fact (3,0,8) false)),
   .basic (.plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,0,9) false)),
   .basic (.plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true)),
   .basic (.plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true)),
   .basic (.plucker ⟨4,0,3,5,8⟩ (Bracket.fact (4,0,8) false)),
   .basic (.plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,5,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,5,6,8⟩ (Bracket.fact (4,6,8) false)),
   .basic (.plucker ⟨4,3,5,6,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨4,3,5,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨4,3,5,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,0,3,1,8⟩ (Bracket.fact (5,0,8) true)),
   .basic (.plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨5,2,3,1,8⟩ (Bracket.fact (5,2,8) true)),
   .basic (.plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) true)),
   .basic (.plucker ⟨5,3,1,6,8⟩ (Bracket.fact (5,6,8) true)),
   .basic (.plucker ⟨5,3,1,6,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,3,1,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true)),
   .basic (.plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true)),
   .basic (.plucker ⟨1,0,3,4,6⟩ (Bracket.fact (1,4,6) false)),
   .basic (.plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false)),
   .basic (.plucker ⟨6,0,3,4,7⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,2,3,4,7⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨7,0,3,4,6⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,6⟩ (Bracket.fact (7,2,4) true))]

def signsX0020 : List SFact := (topReplay initialX0020 deductionsX0020).getD []

theorem traceX0020_checked : topReplay initialX0020 deductionsX0020 = some signsX0020 := by
  decide +kernel

def assumptionsX0021 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (1,8,9) false]

def initialX0021 : List SFact := assumptionsX0021 ++ startingSigns .topTop false

def deductionsX0021 : List TopDeduction :=
  [.basic (.plucker ⟨3,0,2,5,8⟩ (Bracket.fact (3,0,8) false)),
   .basic (.plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,0,9) false)),
   .basic (.plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true)),
   .basic (.plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true)),
   .basic (.plucker ⟨4,0,3,5,8⟩ (Bracket.fact (4,0,8) false)),
   .basic (.plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,5,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,5,6,8⟩ (Bracket.fact (4,6,8) false)),
   .basic (.plucker ⟨4,3,5,6,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨4,3,5,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨4,3,5,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,0,3,1,8⟩ (Bracket.fact (5,0,8) true)),
   .basic (.plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨5,2,3,1,8⟩ (Bracket.fact (5,2,8) true)),
   .basic (.plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) true)),
   .basic (.plucker ⟨5,3,1,6,8⟩ (Bracket.fact (5,6,8) true)),
   .basic (.plucker ⟨5,3,1,6,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,3,1,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true)),
   .basic (.plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true)),
   .basic (.plucker ⟨1,0,3,4,6⟩ (Bracket.fact (1,4,6) false)),
   .basic (.plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false)),
   .basic (.plucker ⟨6,0,3,4,7⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,3,5,7⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,8) true)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,0,5,7,8⟩ (Bracket.fact (6,7,8) true)),
   .basic (.plucker ⟨6,0,5,7,9⟩ (Bracket.fact (6,7,9) true)),
   .basic (.plucker ⟨6,2,3,4,7⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,7⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,8) true)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨7,0,3,4,6⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,0,3,5,6⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,8) true)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,4,6⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,6⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,8) true)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,9) true))]

def signsX0021 : List SFact := (topReplay initialX0021 deductionsX0021).getD []

theorem traceX0021_checked : topReplay initialX0021 deductionsX0021 = some signsX0021 := by
  decide +kernel

def assumptionsX0022 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false, Bracket.fact (1,8,9) false]

def initialX0022 : List SFact := assumptionsX0022 ++ startingSigns .topTop true

def deductionsX0022 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,1,6⟩ (Bracket.fact (2,4,6) true)),
   .basic (.plucker ⟨2,0,5,1,6⟩ (Bracket.fact (2,5,6) true)),
   .basic (.plucker ⟨3,0,2,5,8⟩ (Bracket.fact (3,0,8) false)),
   .basic (.plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,0,9) false)),
   .basic (.plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true)),
   .basic (.plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true)),
   .basic (.plucker ⟨4,0,3,5,8⟩ (Bracket.fact (4,0,8) false)),
   .basic (.plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,5,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,2,3,6,7⟩ (Bracket.fact (4,2,7) false)),
   .basic (.plucker ⟨4,2,5,6,8⟩ (Bracket.fact (4,6,8) false)),
   .basic (.plucker ⟨4,2,5,6,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨4,2,5,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨4,2,5,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,0,3,1,8⟩ (Bracket.fact (5,0,8) true)),
   .basic (.plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨5,2,3,1,8⟩ (Bracket.fact (5,2,8) true)),
   .basic (.plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) true)),
   .basic (.plucker ⟨5,2,3,6,7⟩ (Bracket.fact (5,2,7) false)),
   .basic (.plucker ⟨5,2,1,6,8⟩ (Bracket.fact (5,6,8) true)),
   .basic (.plucker ⟨5,2,1,6,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,2,1,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,2,1,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true)),
   .basic (.plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true)),
   .basic (.plucker ⟨1,0,2,4,6⟩ (Bracket.fact (1,4,6) false)),
   .basic (.plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false)),
   .basic (.plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,2,5,7⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,8) true)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,0,5,7,8⟩ (Bracket.fact (6,7,8) false)),
   .basic (.plucker ⟨6,0,5,7,9⟩ (Bracket.fact (6,7,9) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,8) true)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,0,2,5,6⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,8) true)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,8) true)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,9) true))]

def signsX0022 : List SFact := (topReplay initialX0022 deductionsX0022).getD []

theorem traceX0022_checked : topReplay initialX0022 deductionsX0022 = some signsX0022 := by
  decide +kernel

def assumptionsX0023 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) true, Bracket.fact (1,8,9) false]

def initialX0023 : List SFact := assumptionsX0023 ++ startingSigns .topTop true

def deductionsX0023 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,1,6⟩ (Bracket.fact (2,4,6) true)),
   .basic (.plucker ⟨2,0,5,1,6⟩ (Bracket.fact (2,5,6) true)),
   .basic (.plucker ⟨3,0,2,5,8⟩ (Bracket.fact (3,0,8) false)),
   .basic (.plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,0,9) false)),
   .basic (.plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true)),
   .basic (.plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true)),
   .basic (.plucker ⟨4,0,3,5,8⟩ (Bracket.fact (4,0,8) false)),
   .basic (.plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,5,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,2,3,6,7⟩ (Bracket.fact (4,2,7) false)),
   .basic (.plucker ⟨4,2,5,6,8⟩ (Bracket.fact (4,6,8) false)),
   .basic (.plucker ⟨4,2,5,6,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨4,2,5,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨4,2,5,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,0,3,1,8⟩ (Bracket.fact (5,0,8) true)),
   .basic (.plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨5,2,3,1,8⟩ (Bracket.fact (5,2,8) true)),
   .basic (.plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) true)),
   .basic (.plucker ⟨5,2,1,6,8⟩ (Bracket.fact (5,6,8) true)),
   .basic (.plucker ⟨5,2,1,6,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,3,1,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true)),
   .basic (.plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true)),
   .basic (.plucker ⟨1,0,2,4,6⟩ (Bracket.fact (1,4,6) false)),
   .basic (.plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false)),
   .basic (.plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,8) true)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,0,4) true))]

def signsX0023 : List SFact := (topReplay initialX0023 deductionsX0023).getD []

theorem traceX0023_checked : topReplay initialX0023 deductionsX0023 = some signsX0023 := by
  decide +kernel

def assumptionsX0024 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) true, Bracket.fact (2,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0024 : List SFact := assumptionsX0024 ++ signsX0023

def deductionsX0024 : List TopDeduction := []

def signsX0024 : List SFact := (topReplay initialX0024 deductionsX0024).getD []

theorem traceX0024_checked : topReplay initialX0024 deductionsX0024 = some signsX0024 := by
  decide +kernel

def assumptionsX0025 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0025 : List SFact := assumptionsX0025 ++ signsX0023

def deductionsX0025 : List TopDeduction := []

def signsX0025 : List SFact := (topReplay initialX0025 deductionsX0025).getD []

theorem traceX0025_checked : topReplay initialX0025 deductionsX0025 = some signsX0025 := by
  decide +kernel

def assumptionsX0026 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0026 : List SFact := assumptionsX0026 ++ signsX0023

def deductionsX0026 : List TopDeduction :=
  [.basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,6,9) true))]

def signsX0026 : List SFact := (topReplay initialX0026 deductionsX0026).getD []

theorem traceX0026_checked : topReplay initialX0026 deductionsX0026 = some signsX0026 := by
  decide +kernel

def assumptionsX0027 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0027 : List SFact := assumptionsX0027 ++ signsX0023

def deductionsX0027 : List TopDeduction :=
  [.basic (.plucker ⟨8,2,4,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,7,9) true))]

def signsX0027 : List SFact := (topReplay initialX0027 deductionsX0027).getD []

theorem traceX0027_checked : topReplay initialX0027 deductionsX0027 = some signsX0027 := by
  decide +kernel

def assumptionsX0028 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0028 : List SFact := assumptionsX0028 ++ signsX0023

def deductionsX0028 : List TopDeduction :=
  [.basic (.plucker ⟨8,2,1,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) true))]

def signsX0028 : List SFact := (topReplay initialX0028 deductionsX0028).getD []

theorem traceX0028_checked : topReplay initialX0028 deductionsX0028 = some signsX0028 := by
  decide +kernel

def assumptionsX0029 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (1,8,9) false]

def initialX0029 : List SFact := assumptionsX0029 ++ startingSigns .topTop true

def deductionsX0029 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,1,6⟩ (Bracket.fact (2,4,6) true)),
   .basic (.plucker ⟨2,0,5,1,6⟩ (Bracket.fact (2,5,6) true)),
   .basic (.plucker ⟨3,0,2,5,8⟩ (Bracket.fact (3,0,8) false)),
   .basic (.plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,0,9) false)),
   .basic (.plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true)),
   .basic (.plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true)),
   .basic (.plucker ⟨4,0,3,5,8⟩ (Bracket.fact (4,0,8) false)),
   .basic (.plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,5,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,2,5,6,8⟩ (Bracket.fact (4,6,8) false)),
   .basic (.plucker ⟨4,2,5,6,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨4,3,5,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨4,3,5,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,0,3,1,8⟩ (Bracket.fact (5,0,8) true)),
   .basic (.plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨5,2,3,1,8⟩ (Bracket.fact (5,2,8) true)),
   .basic (.plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) true)),
   .basic (.plucker ⟨5,2,1,6,8⟩ (Bracket.fact (5,6,8) true)),
   .basic (.plucker ⟨5,2,1,6,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,3,1,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true)),
   .basic (.plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true)),
   .basic (.plucker ⟨1,0,2,4,6⟩ (Bracket.fact (1,4,6) false)),
   .basic (.plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,8) true)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨6,2,4,7,8⟩ (Bracket.fact (6,7,8) true)),
   .basic (.plucker ⟨6,2,4,7,9⟩ (Bracket.fact (6,7,9) true))]

def signsX0029 : List SFact := (topReplay initialX0029 deductionsX0029).getD []

theorem traceX0029_checked : topReplay initialX0029 deductionsX0029 = some signsX0029 := by
  decide +kernel

def assumptionsX0030 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) true, Bracket.fact (2,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0030 : List SFact := assumptionsX0030 ++ signsX0029

def deductionsX0030 : List TopDeduction := []

def signsX0030 : List SFact := (topReplay initialX0030 deductionsX0030).getD []

theorem traceX0030_checked : topReplay initialX0030 deductionsX0030 = some signsX0030 := by
  decide +kernel

def assumptionsX0031 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0031 : List SFact := assumptionsX0031 ++ signsX0029

def deductionsX0031 : List TopDeduction := []

def signsX0031 : List SFact := (topReplay initialX0031 deductionsX0031).getD []

theorem traceX0031_checked : topReplay initialX0031 deductionsX0031 = some signsX0031 := by
  decide +kernel

def assumptionsX0032 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0032 : List SFact := assumptionsX0032 ++ signsX0029

def deductionsX0032 : List TopDeduction :=
  [.basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,6,9) true))]

def signsX0032 : List SFact := (topReplay initialX0032 deductionsX0032).getD []

theorem traceX0032_checked : topReplay initialX0032 deductionsX0032 = some signsX0032 := by
  decide +kernel

def assumptionsX0033 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0033 : List SFact := assumptionsX0033 ++ signsX0029

def deductionsX0033 : List TopDeduction :=
  [.basic (.plucker ⟨8,2,4,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,7,9) true))]

def signsX0033 : List SFact := (topReplay initialX0033 deductionsX0033).getD []

theorem traceX0033_checked : topReplay initialX0033 deductionsX0033 = some signsX0033 := by
  decide +kernel

def assumptionsX0034 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0034 : List SFact := assumptionsX0034 ++ signsX0029

def deductionsX0034 : List TopDeduction :=
  [.basic (.plucker ⟨8,2,1,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) true))]

def signsX0034 : List SFact := (topReplay initialX0034 deductionsX0034).getD []

theorem traceX0034_checked : topReplay initialX0034 deductionsX0034 = some signsX0034 := by
  decide +kernel

def assumptionsX0036 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (1,8,9) false]

def initialX0036 : List SFact := assumptionsX0036 ++ startingSigns .topTop true

def deductionsX0036 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,1,6⟩ (Bracket.fact (2,4,6) true)),
   .basic (.plucker ⟨2,0,5,1,6⟩ (Bracket.fact (2,5,6) true)),
   .basic (.plucker ⟨3,0,2,5,8⟩ (Bracket.fact (3,0,8) false)),
   .basic (.plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,0,9) false)),
   .basic (.plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true)),
   .basic (.plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true)),
   .basic (.plucker ⟨4,0,3,5,8⟩ (Bracket.fact (4,0,8) false)),
   .basic (.plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,5,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,2,5,6,8⟩ (Bracket.fact (4,6,8) false)),
   .basic (.plucker ⟨4,2,5,6,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨4,3,5,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨4,3,5,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,0,3,1,8⟩ (Bracket.fact (5,0,8) true)),
   .basic (.plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨5,2,3,1,8⟩ (Bracket.fact (5,2,8) true)),
   .basic (.plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) true)),
   .basic (.plucker ⟨5,2,1,6,8⟩ (Bracket.fact (5,6,8) true)),
   .basic (.plucker ⟨5,2,1,6,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,3,1,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true)),
   .basic (.plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true)),
   .basic (.plucker ⟨1,0,2,4,6⟩ (Bracket.fact (1,4,6) false)),
   .basic (.plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,8) true)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) true)),
   .basic (.plucker ⟨6,2,3,7,9⟩ (Bracket.fact (6,7,9) true))]

def signsX0036 : List SFact := (topReplay initialX0036 deductionsX0036).getD []

theorem traceX0036_checked : topReplay initialX0036 deductionsX0036 = some signsX0036 := by
  decide +kernel

def assumptionsX0037 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) true, Bracket.fact (2,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0037 : List SFact := assumptionsX0037 ++ signsX0036

def deductionsX0037 : List TopDeduction := []

def signsX0037 : List SFact := (topReplay initialX0037 deductionsX0037).getD []

theorem traceX0037_checked : topReplay initialX0037 deductionsX0037 = some signsX0037 := by
  decide +kernel

def assumptionsX0038 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0038 : List SFact := assumptionsX0038 ++ signsX0036

def deductionsX0038 : List TopDeduction := []

def signsX0038 : List SFact := (topReplay initialX0038 deductionsX0038).getD []

theorem traceX0038_checked : topReplay initialX0038 deductionsX0038 = some signsX0038 := by
  decide +kernel

def assumptionsX0039 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0039 : List SFact := assumptionsX0039 ++ signsX0036

def deductionsX0039 : List TopDeduction :=
  [.basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,6,9) true))]

def signsX0039 : List SFact := (topReplay initialX0039 deductionsX0039).getD []

theorem traceX0039_checked : topReplay initialX0039 deductionsX0039 = some signsX0039 := by
  decide +kernel

def assumptionsX0040 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0040 : List SFact := assumptionsX0040 ++ signsX0036

def deductionsX0040 : List TopDeduction :=
  [.basic (.plucker ⟨8,2,4,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,7,9) true))]

def signsX0040 : List SFact := (topReplay initialX0040 deductionsX0040).getD []

theorem traceX0040_checked : topReplay initialX0040 deductionsX0040 = some signsX0040 := by
  decide +kernel

def assumptionsX0041 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0041 : List SFact := assumptionsX0041 ++ signsX0036

def deductionsX0041 : List TopDeduction :=
  [.basic (.plucker ⟨8,2,1,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) true))]

def signsX0041 : List SFact := (topReplay initialX0041 deductionsX0041).getD []

theorem traceX0041_checked : topReplay initialX0041 deductionsX0041 = some signsX0041 := by
  decide +kernel

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
