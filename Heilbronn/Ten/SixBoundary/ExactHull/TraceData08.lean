module

public import Heilbronn.Ten.SixBoundary.ExactHull.Signs
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.LineCut

/-! The printed orientation tree for one lower-line root. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cover SignTrace
open TwoLowerCaps (TopDeduction topReplay)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def assumptionsN0543 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialN0543 : List SFact := assumptionsN0543 ++ startingSigns true

def deductionsN0543 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,1,6⟩ (Bracket.fact (2,4,6) true)),
   .basic (.plucker ⟨2,0,5,1,6⟩ (Bracket.fact (2,5,6) true)),
   .basic (.plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false)),
   .basic (.plucker ⟨3,0,2,1,9⟩ (Bracket.fact (3,0,9) false)),
   .basic (.plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true)),
   .basic (.plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true)),
   .basic (.plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true)),
   .basic (.plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true)),
   .basic (.plucker ⟨1,0,2,4,6⟩ (Bracket.fact (1,4,6) false)),
   .basic (.plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false)),
   .basic (.plucker ⟨6,2,3,1,8⟩ (Bracket.fact (6,2,8) true)),
   .basic (.plucker ⟨6,2,3,1,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) true)),
   .basic (.plucker ⟨6,2,3,7,9⟩ (Bracket.fact (6,7,9) true))]

def signsN0543 : List SFact := (deductionsN0543.reverse.map TopDeduction.fact) ++ initialN0543

theorem traceN0543_checked : topReplay initialN0543 deductionsN0543 = some signsN0543 := by
  decide +kernel

def assumptionsN0544 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialN0544 : List SFact := assumptionsN0544 ++ signsN0543

def deductionsN0544 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,1,9⟩ (Bracket.fact (8,4,1) true)),
   .basic (.plucker ⟨9,3,4,1,8⟩ (Bracket.fact (9,4,1) true))]

def signsN0544 : List SFact := (deductionsN0544.reverse.map TopDeduction.fact) ++ initialN0544

theorem traceN0544_checked : topReplay initialN0544 deductionsN0544 = some signsN0544 := by
  decide +kernel

def assumptionsN0545 : List SFact := [Bracket.fact (6,8,9) true]

def initialN0545 : List SFact := assumptionsN0545 ++ signsN0544

def deductionsN0545 : List TopDeduction :=
  [.basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) false))]

def signsN0545 : List SFact := (deductionsN0545.reverse.map TopDeduction.fact) ++ initialN0545

theorem traceN0545_checked : topReplay initialN0545 deductionsN0545 = some signsN0545 := by
  decide +kernel

def assumptionsN0546 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0546 : List SFact := assumptionsN0546 ++ signsN0545

def deductionsN0546 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨0,3,6,7,4,0⟩),
   .basic (.via ⟨0,3,4,7,5,0⟩)]

def signsN0546 : List SFact := (deductionsN0546.reverse.map TopDeduction.fact) ++ initialN0546

theorem traceN0546_checked : topReplay initialN0546 deductionsN0546 = some signsN0546 := by
  decide +kernel

def assumptionsN0547 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0547 : List SFact := assumptionsN0547 ++ signsN0545

def deductionsN0547 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,2,3,8,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,2,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨0,3,6,7,5,0⟩)]

def signsN0547 : List SFact := (deductionsN0547.reverse.map TopDeduction.fact) ++ initialN0547

theorem traceN0547_checked : topReplay initialN0547 deductionsN0547 = some signsN0547 := by
  decide +kernel

def assumptionsN0548 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0548 : List SFact := assumptionsN0548 ++ signsN0545

def deductionsN0548 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,2,3,8,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,2,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) false)),
   .basic (.plucker ⟨5,2,4,8,9⟩ (Bracket.fact (5,2,9) false)),
   .basic (.plucker ⟨5,2,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false)),
   .basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) false)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false))]

def signsN0548 : List SFact := (deductionsN0548.reverse.map TopDeduction.fact) ++ initialN0548

theorem traceN0548_checked : topReplay initialN0548 deductionsN0548 = some signsN0548 := by
  decide +kernel

def assumptionsN0549 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0549 : List SFact := assumptionsN0549 ++ signsN0545

def deductionsN0549 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,2,6,9⟩ (Bracket.fact (8,0,9) false))]

def signsN0549 : List SFact := (deductionsN0549.reverse.map TopDeduction.fact) ++ initialN0549

theorem traceN0549_checked : topReplay initialN0549 deductionsN0549 = some signsN0549 := by
  decide +kernel

def assumptionsN0550 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0550 : List SFact := assumptionsN0550 ++ signsN0549

def deductionsN0550 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) true)),
   .basic (.plucker ⟨6,0,2,4,9⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false)),
   .basic (.via ⟨0,3,6,7,4,0⟩),
   .basic (.via ⟨3,4,6,8,4,0⟩),
   .basic (.via ⟨0,3,4,7,5,0⟩),
   .basic (.via ⟨0,3,4,8,5,0⟩)]

def signsN0550 : List SFact := (deductionsN0550.reverse.map TopDeduction.fact) ++ initialN0550

theorem traceN0550_checked : topReplay initialN0550 deductionsN0550 = some signsN0550 := by
  decide +kernel

def assumptionsN0551 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0551 : List SFact := assumptionsN0551 ++ signsN0549

def deductionsN0551 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) true)),
   .basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨9,0,5,1,6⟩ (Bracket.fact (9,0,5) false)),
   .basic (.via ⟨0,3,6,7,5,0⟩),
   .basic (.via ⟨3,4,6,8,5,0⟩)]

def signsN0551 : List SFact := (deductionsN0551.reverse.map TopDeduction.fact) ++ initialN0551

theorem traceN0551_checked : topReplay initialN0551 deductionsN0551 = some signsN0551 := by
  decide +kernel

def assumptionsN0552 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0552 : List SFact := assumptionsN0552 ++ signsN0549

def deductionsN0552 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) true)),
   .basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,2,9) false)),
   .basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) false))]

def signsN0552 : List SFact := (deductionsN0552.reverse.map TopDeduction.fact) ++ initialN0552

theorem traceN0552_checked : topReplay initialN0552 deductionsN0552 = some signsN0552 := by
  decide +kernel

def assumptionsN0553 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0553 : List SFact := assumptionsN0553 ++ signsN0549

def deductionsN0553 : List TopDeduction := []

def signsN0553 : List SFact := (deductionsN0553.reverse.map TopDeduction.fact) ++ initialN0553

theorem traceN0553_checked : topReplay initialN0553 deductionsN0553 = some signsN0553 := by
  decide +kernel

def assumptionsN0554 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0554 : List SFact := assumptionsN0554 ++ signsN0549

def deductionsN0554 : List TopDeduction :=
  [.basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨6,0,2,4,9⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨9,0,2,4,6⟩ (Bracket.fact (9,0,4) true))]

def signsN0554 : List SFact := (deductionsN0554.reverse.map TopDeduction.fact) ++ initialN0554

theorem traceN0554_checked : topReplay initialN0554 deductionsN0554 = some signsN0554 := by
  decide +kernel

def assumptionsN0555 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0555 : List SFact := assumptionsN0555 ++ signsN0554

def deductionsN0555 : List TopDeduction :=
  [.basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨9,0,4,5,7⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,4,5,7⟩ (Bracket.fact (9,2,5) false)),
   .basic (.via ⟨3,4,9,8,5,0⟩),
   .basic (.via ⟨3,4,9,8,5,2⟩)]

def signsN0555 : List SFact := (deductionsN0555.reverse.map TopDeduction.fact) ++ initialN0555

theorem traceN0555_checked : topReplay initialN0555 deductionsN0555 = some signsN0555 := by
  decide +kernel

def assumptionsN0556 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0556 : List SFact := assumptionsN0556 ++ signsN0554

def deductionsN0556 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,3,9) false))]

def signsN0556 : List SFact := (deductionsN0556.reverse.map TopDeduction.fact) ++ initialN0556

theorem traceN0556_checked : topReplay initialN0556 deductionsN0556 = some signsN0556 := by
  decide +kernel

def assumptionsN0557 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0557 : List SFact := assumptionsN0557 ++ signsN0554

def deductionsN0557 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨9,0,4,5,7⟩ (Bracket.fact (9,0,5) false)),
   .basic (.via ⟨3,4,9,8,5,0⟩)]

def signsN0557 : List SFact := (deductionsN0557.reverse.map TopDeduction.fact) ++ initialN0557

theorem traceN0557_checked : topReplay initialN0557 deductionsN0557 = some signsN0557 := by
  decide +kernel

def assumptionsN0558 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0558 : List SFact := assumptionsN0558 ++ signsN0554

def deductionsN0558 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨9,2,3,5,7⟩ (Bracket.fact (9,2,5) true))]

def signsN0558 : List SFact := (deductionsN0558.reverse.map TopDeduction.fact) ++ initialN0558

theorem traceN0558_checked : topReplay initialN0558 deductionsN0558 = some signsN0558 := by
  decide +kernel

def assumptionsN0559 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0559 : List SFact := assumptionsN0559 ++ signsN0554

def deductionsN0559 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,9⟩ (Bracket.fact (0,4,7) true)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,8) true))]

def signsN0559 : List SFact := (deductionsN0559.reverse.map TopDeduction.fact) ++ initialN0559

theorem traceN0559_checked : topReplay initialN0559 deductionsN0559 = some signsN0559 := by
  decide +kernel

def assumptionsN0560 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0560 : List SFact := assumptionsN0560 ++ signsN0554

def deductionsN0560 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,9⟩ (Bracket.fact (0,4,7) true)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨9,0,3,5,7⟩ (Bracket.fact (9,0,5) true)),
   .basic (.plucker ⟨9,2,3,5,7⟩ (Bracket.fact (9,2,5) true)),
   .basic (.via ⟨0,7,1,6,0,5⟩)]

def signsN0560 : List SFact := (deductionsN0560.reverse.map TopDeduction.fact) ++ initialN0560

theorem traceN0560_checked : topReplay initialN0560 deductionsN0560 = some signsN0560 := by
  decide +kernel

def assumptionsN0561 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0561 : List SFact := assumptionsN0561 ++ signsN0549

def deductionsN0561 : List TopDeduction :=
  [.basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,2,9) false)),
   .basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) false)),
   .basic (.plucker ⟨6,0,2,4,9⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨9,0,2,4,6⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,0,2,5,6⟩ (Bracket.fact (9,0,5) true))]

def signsN0561 : List SFact := (deductionsN0561.reverse.map TopDeduction.fact) ++ initialN0561

theorem traceN0561_checked : topReplay initialN0561 deductionsN0561 = some signsN0561 := by
  decide +kernel

def assumptionsN0562 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0562 : List SFact := assumptionsN0562 ++ signsN0545

def deductionsN0562 : List TopDeduction :=
  [.basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,2,3,8,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,2,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨8,0,2,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,2,4,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.via ⟨0,8,1,9,0,4⟩)]

def signsN0562 : List SFact := (deductionsN0562.reverse.map TopDeduction.fact) ++ initialN0562

theorem traceN0562_checked : topReplay initialN0562 deductionsN0562 = some signsN0562 := by
  decide +kernel

def assumptionsN0563 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0563 : List SFact := assumptionsN0563 ++ signsN0545

def deductionsN0563 : List TopDeduction :=
  [.basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,2,3,8,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,2,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) false)),
   .basic (.plucker ⟨5,2,4,8,9⟩ (Bracket.fact (5,2,9) false)),
   .basic (.plucker ⟨5,2,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false)),
   .basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) false)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨8,0,2,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,2,4,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,0,2,5,6⟩ (Bracket.fact (8,0,5) true)),
   .basic (.via ⟨0,8,1,9,0,4⟩),
   .basic (.via ⟨0,8,1,9,0,5⟩)]

def signsN0563 : List SFact := (deductionsN0563.reverse.map TopDeduction.fact) ++ initialN0563

theorem traceN0563_checked : topReplay initialN0563 deductionsN0563 = some signsN0563 := by
  decide +kernel

def assumptionsN0564 : List SFact := [Bracket.fact (6,8,9) false]

def initialN0564 : List SFact := assumptionsN0564 ++ signsN0544

def deductionsN0564 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,4,6) true)),
   .basic (.plucker ⟨8,4,5,1,6⟩ (Bracket.fact (8,5,6) true)),
   .basic (.plucker ⟨9,3,4,6,8⟩ (Bracket.fact (9,4,6) true)),
   .basic (.plucker ⟨9,4,5,1,6⟩ (Bracket.fact (9,5,6) true))]

def signsN0564 : List SFact := (deductionsN0564.reverse.map TopDeduction.fact) ++ initialN0564

theorem traceN0564_checked : topReplay initialN0564 deductionsN0564 = some signsN0564 := by
  decide +kernel

def assumptionsN0565 : List SFact := [Bracket.fact (7,8,9) true]

def initialN0565 : List SFact := assumptionsN0565 ++ signsN0564

def deductionsN0565 : List TopDeduction := []

def signsN0565 : List SFact := (deductionsN0565.reverse.map TopDeduction.fact) ++ initialN0565

theorem traceN0565_checked : topReplay initialN0565 deductionsN0565 = some signsN0565 := by
  decide +kernel

def assumptionsN0566 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0566 : List SFact := assumptionsN0566 ++ signsN0565

def deductionsN0566 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false)),
   .basic (.via ⟨0,3,6,7,4,0⟩),
   .basic (.via ⟨0,3,4,7,5,0⟩)]

def signsN0566 : List SFact := (deductionsN0566.reverse.map TopDeduction.fact) ++ initialN0566

theorem traceN0566_checked : topReplay initialN0566 deductionsN0566 = some signsN0566 := by
  decide +kernel

def assumptionsN0567 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0567 : List SFact := assumptionsN0567 ++ signsN0565

def deductionsN0567 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) true))]

def signsN0567 : List SFact := (deductionsN0567.reverse.map TopDeduction.fact) ++ initialN0567

theorem traceN0567_checked : topReplay initialN0567 deductionsN0567 = some signsN0567 := by
  decide +kernel

def assumptionsN0568 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0568 : List SFact := assumptionsN0568 ++ signsN0567

def deductionsN0568 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) false)),
   .basic (.plucker ⟨8,2,4,5,1⟩ (Bracket.fact (8,2,5) false))]

def signsN0568 : List SFact := (deductionsN0568.reverse.map TopDeduction.fact) ++ initialN0568

theorem traceN0568_checked : topReplay initialN0568 deductionsN0568 = some signsN0568 := by
  decide +kernel

def assumptionsN0569 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0569 : List SFact := assumptionsN0569 ++ signsN0567

def deductionsN0569 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) false)),
   .basic (.plucker ⟨8,0,5,1,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,5,1,7⟩ (Bracket.fact (8,2,5) false))]

def signsN0569 : List SFact := (deductionsN0569.reverse.map TopDeduction.fact) ++ initialN0569

theorem traceN0569_checked : topReplay initialN0569 deductionsN0569 = some signsN0569 := by
  decide +kernel

def assumptionsN0570 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0570 : List SFact := assumptionsN0570 ++ signsN0567

def deductionsN0570 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) false))]

def signsN0570 : List SFact := (deductionsN0570.reverse.map TopDeduction.fact) ++ initialN0570

theorem traceN0570_checked : topReplay initialN0570 deductionsN0570 = some signsN0570 := by
  decide +kernel

def assumptionsN0571 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0571 : List SFact := assumptionsN0571 ++ signsN0567

def deductionsN0571 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) false))]

def signsN0571 : List SFact := (deductionsN0571.reverse.map TopDeduction.fact) ++ initialN0571

theorem traceN0571_checked : topReplay initialN0571 deductionsN0571 = some signsN0571 := by
  decide +kernel

def assumptionsN0572 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0572 : List SFact := assumptionsN0572 ++ signsN0567

def deductionsN0572 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,5,1,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.via ⟨2,8,1,9,2,4⟩)]

def signsN0572 : List SFact := (deductionsN0572.reverse.map TopDeduction.fact) ++ initialN0572

theorem traceN0572_checked : topReplay initialN0572 deductionsN0572 = some signsN0572 := by
  decide +kernel

def assumptionsN0573 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0573 : List SFact := assumptionsN0573 ++ signsN0567

def deductionsN0573 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨2,8,1,9,2,4⟩),
   .basic (.via ⟨2,8,1,9,2,5⟩)]

def signsN0573 : List SFact := (deductionsN0573.reverse.map TopDeduction.fact) ++ initialN0573

theorem traceN0573_checked : topReplay initialN0573 deductionsN0573 = some signsN0573 := by
  decide +kernel

def assumptionsN0574 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0574 : List SFact := assumptionsN0574 ++ signsN0567

def deductionsN0574 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) false))]

def signsN0574 : List SFact := (deductionsN0574.reverse.map TopDeduction.fact) ++ initialN0574

theorem traceN0574_checked : topReplay initialN0574 deductionsN0574 = some signsN0574 := by
  decide +kernel

def assumptionsN0575 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0575 : List SFact := assumptionsN0575 ++ signsN0567

def deductionsN0575 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.via ⟨0,7,1,6,0,4⟩),
   .basic (.via ⟨0,8,1,9,0,4⟩),
   .basic (.via ⟨0,4,1,9,2,4⟩)]

def signsN0575 : List SFact := (deductionsN0575.reverse.map TopDeduction.fact) ++ initialN0575

theorem traceN0575_checked : topReplay initialN0575 deductionsN0575 = some signsN0575 := by
  decide +kernel

def assumptionsN0576 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0576 : List SFact := assumptionsN0576 ++ signsN0567

def deductionsN0576 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) false)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,7,1,6,0,4⟩),
   .basic (.via ⟨0,8,1,9,0,4⟩),
   .basic (.via ⟨0,7,1,6,0,5⟩),
   .basic (.via ⟨0,8,1,9,0,5⟩),
   .basic (.via ⟨0,4,1,9,2,4⟩),
   .basic (.via ⟨0,5,1,9,2,5⟩)]

def signsN0576 : List SFact := (deductionsN0576.reverse.map TopDeduction.fact) ++ initialN0576

theorem traceN0576_checked : topReplay initialN0576 deductionsN0576 = some signsN0576 := by
  decide +kernel

def assumptionsN0577 : List SFact := [Bracket.fact (7,8,9) false]

def initialN0577 : List SFact := assumptionsN0577 ++ signsN0564

def deductionsN0577 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,4,7) true)),
   .basic (.plucker ⟨8,4,5,1,7⟩ (Bracket.fact (8,5,7) true)),
   .basic (.plucker ⟨9,3,4,7,8⟩ (Bracket.fact (9,4,7) true)),
   .basic (.plucker ⟨9,4,5,1,7⟩ (Bracket.fact (9,5,7) true))]

def signsN0577 : List SFact := (deductionsN0577.reverse.map TopDeduction.fact) ++ initialN0577

theorem traceN0577_checked : topReplay initialN0577 deductionsN0577 = some signsN0577 := by
  decide +kernel

def assumptionsN0578 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialN0578 : List SFact := assumptionsN0578 ++ signsN0543

def deductionsN0578 : List TopDeduction := []

def signsN0578 : List SFact := (deductionsN0578.reverse.map TopDeduction.fact) ++ initialN0578

theorem traceN0578_checked : topReplay initialN0578 deductionsN0578 = some signsN0578 := by
  decide +kernel

def assumptionsN0579 : List SFact := [Bracket.fact (6,8,9) true]

def initialN0579 : List SFact := assumptionsN0579 ++ signsN0578

def deductionsN0579 : List TopDeduction :=
  [.basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,4,6) false)),
   .basic (.plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) false)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,4,6,8⟩ (Bracket.fact (9,4,6) false)),
   .basic (.plucker ⟨9,3,4,6,7⟩ (Bracket.fact (9,4,7) false)),
   .basic (.via ⟨4,5,9,8,2,4⟩),
   .basic (.via ⟨2,3,6,7,4,8⟩)]

def signsN0579 : List SFact := (deductionsN0579.reverse.map TopDeduction.fact) ++ initialN0579

theorem traceN0579_checked : topReplay initialN0579 deductionsN0579 = some signsN0579 := by
  decide +kernel

def assumptionsN0580 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0580 : List SFact := assumptionsN0580 ++ signsN0579

def deductionsN0580 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨0,3,6,7,5,0⟩)]

def signsN0580 : List SFact := (deductionsN0580.reverse.map TopDeduction.fact) ++ initialN0580

theorem traceN0580_checked : topReplay initialN0580 deductionsN0580 = some signsN0580 := by
  decide +kernel

def assumptionsN0581 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0581 : List SFact := assumptionsN0581 ++ signsN0579

def deductionsN0581 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) false)),
   .basic (.plucker ⟨5,2,4,8,9⟩ (Bracket.fact (5,2,9) false)),
   .basic (.plucker ⟨5,2,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false)),
   .basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) false)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false))]

def signsN0581 : List SFact := (deductionsN0581.reverse.map TopDeduction.fact) ++ initialN0581

theorem traceN0581_checked : topReplay initialN0581 deductionsN0581 = some signsN0581 := by
  decide +kernel

def assumptionsN0582 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0582 : List SFact := assumptionsN0582 ++ signsN0579

def deductionsN0582 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨8,0,2,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,2,6,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨9,0,2,4,8⟩ (Bracket.fact (9,0,4) true))]

def signsN0582 : List SFact := (deductionsN0582.reverse.map TopDeduction.fact) ++ initialN0582

theorem traceN0582_checked : topReplay initialN0582 deductionsN0582 = some signsN0582 := by
  decide +kernel

def assumptionsN0583 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0583 : List SFact := assumptionsN0583 ++ signsN0579

def deductionsN0583 : List TopDeduction :=
  [.basic (.plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) false)),
   .basic (.plucker ⟨5,2,4,8,9⟩ (Bracket.fact (5,2,9) false)),
   .basic (.plucker ⟨5,2,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false)),
   .basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) false)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨8,0,2,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,2,5,6⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨9,0,2,4,8⟩ (Bracket.fact (9,0,4) true)),
   .basic (.via ⟨0,8,1,9,0,5⟩)]

def signsN0583 : List SFact := (deductionsN0583.reverse.map TopDeduction.fact) ++ initialN0583

theorem traceN0583_checked : topReplay initialN0583 deductionsN0583 = some signsN0583 := by
  decide +kernel

def assumptionsN0584 : List SFact := [Bracket.fact (6,8,9) false]

def initialN0584 : List SFact := assumptionsN0584 ++ signsN0578

def deductionsN0584 : List TopDeduction :=
  [.basic (.plucker ⟨8,5,1,6,9⟩ (Bracket.fact (8,5,6) true)),
   .basic (.plucker ⟨9,5,1,6,8⟩ (Bracket.fact (9,5,6) true))]

def signsN0584 : List SFact := (deductionsN0584.reverse.map TopDeduction.fact) ++ initialN0584

theorem traceN0584_checked : topReplay initialN0584 deductionsN0584 = some signsN0584 := by
  decide +kernel

def assumptionsN0585 : List SFact := [Bracket.fact (7,8,9) true]

def initialN0585 : List SFact := assumptionsN0585 ++ signsN0584

def deductionsN0585 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,4,7) false)),
   .basic (.plucker ⟨9,3,4,7,8⟩ (Bracket.fact (9,4,7) false))]

def signsN0585 : List SFact := (deductionsN0585.reverse.map TopDeduction.fact) ++ initialN0585

theorem traceN0585_checked : topReplay initialN0585 deductionsN0585 = some signsN0585 := by
  decide +kernel

def assumptionsN0586 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0586 : List SFact := assumptionsN0586 ++ signsN0585

def deductionsN0586 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨9,0,5,1,8⟩ (Bracket.fact (9,0,5) false)),
   .basic (.via ⟨0,3,6,7,4,0⟩),
   .basic (.via ⟨0,3,8,9,4,0⟩),
   .basic (.via ⟨0,3,4,7,5,0⟩)]

def signsN0586 : List SFact := (deductionsN0586.reverse.map TopDeduction.fact) ++ initialN0586

theorem traceN0586_checked : topReplay initialN0586 deductionsN0586 = some signsN0586 := by
  decide +kernel

def assumptionsN0587 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0587 : List SFact := assumptionsN0587 ++ signsN0585

def deductionsN0587 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨9,0,5,1,8⟩ (Bracket.fact (9,0,5) false)),
   .basic (.via ⟨0,3,6,7,5,0⟩)]

def signsN0587 : List SFact := (deductionsN0587.reverse.map TopDeduction.fact) ++ initialN0587

theorem traceN0587_checked : topReplay initialN0587 deductionsN0587 = some signsN0587 := by
  decide +kernel

def assumptionsN0588 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0588 : List SFact := assumptionsN0588 ++ signsN0585

def deductionsN0588 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) true))]

def signsN0588 : List SFact := (deductionsN0588.reverse.map TopDeduction.fact) ++ initialN0588

theorem traceN0588_checked : topReplay initialN0588 deductionsN0588 = some signsN0588 := by
  decide +kernel

def assumptionsN0589 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0589 : List SFact := assumptionsN0589 ++ signsN0585

def deductionsN0589 : List TopDeduction :=
  [.basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨8,0,2,4,6⟩ (Bracket.fact (8,0,4) true))]

def signsN0589 : List SFact := (deductionsN0589.reverse.map TopDeduction.fact) ++ initialN0589

theorem traceN0589_checked : topReplay initialN0589 deductionsN0589 = some signsN0589 := by
  decide +kernel

def assumptionsN0590 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0590 : List SFact := assumptionsN0590 ++ signsN0589

def deductionsN0590 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true))]

def signsN0590 : List SFact := (deductionsN0590.reverse.map TopDeduction.fact) ++ initialN0590

theorem traceN0590_checked : topReplay initialN0590 deductionsN0590 = some signsN0590 := by
  decide +kernel

def assumptionsN0591 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0591 : List SFact := assumptionsN0591 ++ signsN0589

def deductionsN0591 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false))]

def signsN0591 : List SFact := (deductionsN0591.reverse.map TopDeduction.fact) ++ initialN0591

theorem traceN0591_checked : topReplay initialN0591 deductionsN0591 = some signsN0591 := by
  decide +kernel

def assumptionsN0592 : List SFact := [Bracket.fact (7,8,9) false]

def initialN0592 : List SFact := assumptionsN0592 ++ signsN0584

def deductionsN0592 : List TopDeduction :=
  [.basic (.plucker ⟨8,5,1,7,9⟩ (Bracket.fact (8,5,7) true)),
   .basic (.plucker ⟨9,5,1,7,8⟩ (Bracket.fact (9,5,7) true))]

def signsN0592 : List SFact := (deductionsN0592.reverse.map TopDeduction.fact) ++ initialN0592

theorem traceN0592_checked : topReplay initialN0592 deductionsN0592 = some signsN0592 := by
  decide +kernel

def assumptionsN0593 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0593 : List SFact := assumptionsN0593 ++ signsN0592

def deductionsN0593 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨9,0,5,1,8⟩ (Bracket.fact (9,0,5) false)),
   .basic (.via ⟨0,3,6,7,4,0⟩),
   .basic (.via ⟨0,3,8,9,4,0⟩)]

def signsN0593 : List SFact := (deductionsN0593.reverse.map TopDeduction.fact) ++ initialN0593

theorem traceN0593_checked : topReplay initialN0593 deductionsN0593 = some signsN0593 := by
  decide +kernel

def assumptionsN0594 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0594 : List SFact := assumptionsN0594 ++ signsN0592

def deductionsN0594 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨9,0,5,1,8⟩ (Bracket.fact (9,0,5) false))]

def signsN0594 : List SFact := (deductionsN0594.reverse.map TopDeduction.fact) ++ initialN0594

theorem traceN0594_checked : topReplay initialN0594 deductionsN0594 = some signsN0594 := by
  decide +kernel

def assumptionsN0595 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0595 : List SFact := assumptionsN0595 ++ signsN0592

def deductionsN0595 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) true))]

def signsN0595 : List SFact := (deductionsN0595.reverse.map TopDeduction.fact) ++ initialN0595

theorem traceN0595_checked : topReplay initialN0595 deductionsN0595 = some signsN0595 := by
  decide +kernel

def assumptionsN0596 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0596 : List SFact := assumptionsN0596 ++ signsN0595

def deductionsN0596 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) false)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.plucker ⟨8,2,4,5,1⟩ (Bracket.fact (8,2,5) false)),
   .basic (.plucker ⟨9,0,5,1,8⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,5,1,8⟩ (Bracket.fact (9,2,5) false)),
   .basic (.via ⟨0,3,8,9,4,0⟩),
   .basic (.via ⟨2,3,8,9,4,2⟩)]

def signsN0596 : List SFact := (deductionsN0596.reverse.map TopDeduction.fact) ++ initialN0596

theorem traceN0596_checked : topReplay initialN0596 deductionsN0596 = some signsN0596 := by
  decide +kernel

def assumptionsN0597 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0597 : List SFact := assumptionsN0597 ++ signsN0595

def deductionsN0597 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,5,1,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.plucker ⟨8,2,5,1,7⟩ (Bracket.fact (8,2,5) false)),
   .basic (.plucker ⟨9,0,5,1,8⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,5,1,8⟩ (Bracket.fact (9,2,5) false))]

def signsN0597 : List SFact := (deductionsN0597.reverse.map TopDeduction.fact) ++ initialN0597

theorem traceN0597_checked : topReplay initialN0597 deductionsN0597 = some signsN0597 := by
  decide +kernel

def assumptionsN0598 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0598 : List SFact := assumptionsN0598 ++ signsN0595

def deductionsN0598 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨9,0,5,1,8⟩ (Bracket.fact (9,0,5) false)),
   .basic (.via ⟨0,3,8,9,4,0⟩)]

def signsN0598 : List SFact := (deductionsN0598.reverse.map TopDeduction.fact) ++ initialN0598

theorem traceN0598_checked : topReplay initialN0598 deductionsN0598 = some signsN0598 := by
  decide +kernel

def assumptionsN0599 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0599 : List SFact := assumptionsN0599 ++ signsN0595

def deductionsN0599 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,5,1,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨9,0,5,1,8⟩ (Bracket.fact (9,0,5) false))]

def signsN0599 : List SFact := (deductionsN0599.reverse.map TopDeduction.fact) ++ initialN0599

theorem traceN0599_checked : topReplay initialN0599 deductionsN0599 = some signsN0599 := by
  decide +kernel

def assumptionsN0600 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0600 : List SFact := assumptionsN0600 ++ signsN0595

def deductionsN0600 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true))]

def signsN0600 : List SFact := (deductionsN0600.reverse.map TopDeduction.fact) ++ initialN0600

theorem traceN0600_checked : topReplay initialN0600 deductionsN0600 = some signsN0600 := by
  decide +kernel

def assumptionsN0601 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0601 : List SFact := assumptionsN0601 ++ signsN0595

def deductionsN0601 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.via ⟨0,7,1,6,0,4⟩)]

def signsN0601 : List SFact := (deductionsN0601.reverse.map TopDeduction.fact) ++ initialN0601

theorem traceN0601_checked : topReplay initialN0601 deductionsN0601 = some signsN0601 := by
  decide +kernel

def assumptionsN0602 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0602 : List SFact := assumptionsN0602 ++ signsN0592

def deductionsN0602 : List TopDeduction :=
  [.basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨8,0,2,4,6⟩ (Bracket.fact (8,0,4) true))]

def signsN0602 : List SFact := (deductionsN0602.reverse.map TopDeduction.fact) ++ initialN0602

theorem traceN0602_checked : topReplay initialN0602 deductionsN0602 = some signsN0602 := by
  decide +kernel

def assumptionsN0603 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0603 : List SFact := assumptionsN0603 ++ signsN0602

def deductionsN0603 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true))]

def signsN0603 : List SFact := (deductionsN0603.reverse.map TopDeduction.fact) ++ initialN0603

theorem traceN0603_checked : topReplay initialN0603 deductionsN0603 = some signsN0603 := by
  decide +kernel

def assumptionsN0604 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0604 : List SFact := assumptionsN0604 ++ signsN0603

def deductionsN0604 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,4,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.plucker ⟨8,2,4,5,7⟩ (Bracket.fact (8,2,5) false)),
   .basic (.plucker ⟨9,0,5,1,8⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,5,1,8⟩ (Bracket.fact (9,2,5) false))]

def signsN0604 : List SFact := (deductionsN0604.reverse.map TopDeduction.fact) ++ initialN0604

theorem traceN0604_checked : topReplay initialN0604 deductionsN0604 = some signsN0604 := by
  decide +kernel

def assumptionsN0605 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0605 : List SFact := assumptionsN0605 ++ signsN0603

def deductionsN0605 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,4,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨9,0,5,1,8⟩ (Bracket.fact (9,0,5) false))]

def signsN0605 : List SFact := (deductionsN0605.reverse.map TopDeduction.fact) ++ initialN0605

theorem traceN0605_checked : topReplay initialN0605 deductionsN0605 = some signsN0605 := by
  decide +kernel

def assumptionsN0606 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0606 : List SFact := assumptionsN0606 ++ signsN0603

def deductionsN0606 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,7) true)),
   .basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true))]

def signsN0606 : List SFact := (deductionsN0606.reverse.map TopDeduction.fact) ++ initialN0606

theorem traceN0606_checked : topReplay initialN0606 deductionsN0606 = some signsN0606 := by
  decide +kernel

def assumptionsN0607 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0607 : List SFact := assumptionsN0607 ++ signsN0602

def deductionsN0607 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false))]

def signsN0607 : List SFact := (deductionsN0607.reverse.map TopDeduction.fact) ++ initialN0607

theorem traceN0607_checked : topReplay initialN0607 deductionsN0607 = some signsN0607 := by
  decide +kernel

def assumptionsN0608 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialN0608 : List SFact := assumptionsN0608 ++ signsN0543

def deductionsN0608 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,5,9⟩ (Bracket.fact (8,3,5) true)),
   .basic (.plucker ⟨9,3,4,5,8⟩ (Bracket.fact (9,3,5) true))]

def signsN0608 : List SFact := (deductionsN0608.reverse.map TopDeduction.fact) ++ initialN0608

theorem traceN0608_checked : topReplay initialN0608 deductionsN0608 = some signsN0608 := by
  decide +kernel

def assumptionsN0609 : List SFact := [Bracket.fact (6,8,9) true]

def initialN0609 : List SFact := assumptionsN0609 ++ signsN0608

def deductionsN0609 : List TopDeduction :=
  [.basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨8,2,5,1,9⟩ (Bracket.fact (8,2,5) true)),
   .basic (.plucker ⟨8,2,5,6,9⟩ (Bracket.fact (8,5,6) false)),
   .basic (.plucker ⟨8,3,4,5,6⟩ (Bracket.fact (8,4,6) false)),
   .basic (.plucker ⟨8,3,4,6,7⟩ (Bracket.fact (8,4,7) false)),
   .basic (.plucker ⟨8,3,5,6,7⟩ (Bracket.fact (8,5,7) false)),
   .basic (.plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) false)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,8⟩ (Bracket.fact (9,2,5) true)),
   .basic (.plucker ⟨9,2,4,6,8⟩ (Bracket.fact (9,4,6) false)),
   .basic (.plucker ⟨9,2,5,6,8⟩ (Bracket.fact (9,5,6) false)),
   .basic (.plucker ⟨9,3,4,6,7⟩ (Bracket.fact (9,4,7) false)),
   .basic (.plucker ⟨9,3,5,6,7⟩ (Bracket.fact (9,5,7) false)),
   .basic (.via ⟨2,5,1,8,2,4⟩)]

def signsN0609 : List SFact := (deductionsN0609.reverse.map TopDeduction.fact) ++ initialN0609

theorem traceN0609_checked : topReplay initialN0609 deductionsN0609 = some signsN0609 := by
  decide +kernel

def assumptionsN0610 : List SFact := [Bracket.fact (6,8,9) false]

def initialN0610 : List SFact := assumptionsN0610 ++ signsN0608

def deductionsN0610 : List TopDeduction := []

def signsN0610 : List SFact := (deductionsN0610.reverse.map TopDeduction.fact) ++ initialN0610

theorem traceN0610_checked : topReplay initialN0610 deductionsN0610 = some signsN0610 := by
  decide +kernel

def assumptionsN0611 : List SFact := [Bracket.fact (7,8,9) true]

def initialN0611 : List SFact := assumptionsN0611 ++ signsN0610

def deductionsN0611 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,4,7) false)),
   .basic (.plucker ⟨8,3,5,7,9⟩ (Bracket.fact (8,5,7) false)),
   .basic (.plucker ⟨9,3,4,7,8⟩ (Bracket.fact (9,4,7) false)),
   .basic (.plucker ⟨9,3,5,7,8⟩ (Bracket.fact (9,5,7) false))]

def signsN0611 : List SFact := (deductionsN0611.reverse.map TopDeduction.fact) ++ initialN0611

theorem traceN0611_checked : topReplay initialN0611 deductionsN0611 = some signsN0611 := by
  decide +kernel

def assumptionsN0612 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0612 : List SFact := assumptionsN0612 ++ signsN0611

def deductionsN0612 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) false))]

def signsN0612 : List SFact := (deductionsN0612.reverse.map TopDeduction.fact) ++ initialN0612

theorem traceN0612_checked : topReplay initialN0612 deductionsN0612 = some signsN0612 := by
  decide +kernel

def assumptionsN0613 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0613 : List SFact := assumptionsN0613 ++ signsN0611

def deductionsN0613 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,8⟩ (Bracket.fact (9,2,5) true))]

def signsN0613 : List SFact := (deductionsN0613.reverse.map TopDeduction.fact) ++ initialN0613

theorem traceN0613_checked : topReplay initialN0613 deductionsN0613 = some signsN0613 := by
  decide +kernel

def assumptionsN0614 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0614 : List SFact := assumptionsN0614 ++ signsN0611

def deductionsN0614 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,6,8) false)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,0,3,5,8⟩ (Bracket.fact (9,0,5) true)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,8⟩ (Bracket.fact (9,2,5) true)),
   .basic (.via ⟨0,7,1,6,0,4⟩),
   .basic (.via ⟨0,7,1,6,0,5⟩)]

def signsN0614 : List SFact := (deductionsN0614.reverse.map TopDeduction.fact) ++ initialN0614

theorem traceN0614_checked : topReplay initialN0614 deductionsN0614 = some signsN0614 := by
  decide +kernel

def assumptionsN0615 : List SFact := [Bracket.fact (7,8,9) false]

def initialN0615 : List SFact := assumptionsN0615 ++ signsN0610

def deductionsN0615 : List TopDeduction := []

def signsN0615 : List SFact := (deductionsN0615.reverse.map TopDeduction.fact) ++ initialN0615

theorem traceN0615_checked : topReplay initialN0615 deductionsN0615 = some signsN0615 := by
  decide +kernel

def assumptionsN0616 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0616 : List SFact := assumptionsN0616 ++ signsN0615

def deductionsN0616 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,3,5,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨0,3,6,7,4,0⟩),
   .basic (.via ⟨0,3,8,9,4,0⟩),
   .basic (.via ⟨0,3,4,7,5,0⟩),
   .basic (.via ⟨0,3,4,9,5,0⟩)]

def signsN0616 : List SFact := (deductionsN0616.reverse.map TopDeduction.fact) ++ initialN0616

theorem traceN0616_checked : topReplay initialN0616 deductionsN0616 = some signsN0616 := by
  decide +kernel

def assumptionsN0617 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0617 : List SFact := assumptionsN0617 ++ signsN0615

def deductionsN0617 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨8,0,3,5,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,0,3,5,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.via ⟨0,3,6,7,5,0⟩),
   .basic (.via ⟨0,3,8,9,5,0⟩)]

def signsN0617 : List SFact := (deductionsN0617.reverse.map TopDeduction.fact) ++ initialN0617

theorem traceN0617_checked : topReplay initialN0617 deductionsN0617 = some signsN0617 := by
  decide +kernel

def assumptionsN0618 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0618 : List SFact := assumptionsN0618 ++ signsN0615

def deductionsN0618 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨5,2,3,6,8⟩ (Bracket.fact (5,2,8) false)),
   .basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false)),
   .basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) true))]

def signsN0618 : List SFact := (deductionsN0618.reverse.map TopDeduction.fact) ++ initialN0618

theorem traceN0618_checked : topReplay initialN0618 deductionsN0618 = some signsN0618 := by
  decide +kernel

def assumptionsN0619 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0619 : List SFact := assumptionsN0619 ++ signsN0615

def deductionsN0619 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) true))]

def signsN0619 : List SFact := (deductionsN0619.reverse.map TopDeduction.fact) ++ initialN0619

theorem traceN0619_checked : topReplay initialN0619 deductionsN0619 = some signsN0619 := by
  decide +kernel

def assumptionsN0620 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0620 : List SFact := assumptionsN0620 ++ signsN0615

def deductionsN0620 : List TopDeduction :=
  [.basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨8,0,2,4,6⟩ (Bracket.fact (8,0,4) true))]

def signsN0620 : List SFact := (deductionsN0620.reverse.map TopDeduction.fact) ++ initialN0620

theorem traceN0620_checked : topReplay initialN0620 deductionsN0620 = some signsN0620 := by
  decide +kernel

def assumptionsN0621 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0621 : List SFact := assumptionsN0621 ++ signsN0620

def deductionsN0621 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true))]

def signsN0621 : List SFact := (deductionsN0621.reverse.map TopDeduction.fact) ++ initialN0621

theorem traceN0621_checked : topReplay initialN0621 deductionsN0621 = some signsN0621 := by
  decide +kernel

def assumptionsN0622 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0622 : List SFact := assumptionsN0622 ++ signsN0621

def deductionsN0622 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,0,3,5,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) false)),
   .basic (.plucker ⟨8,2,3,5,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.via ⟨0,3,8,9,5,0⟩),
   .basic (.via ⟨2,3,8,9,5,2⟩)]

def signsN0622 : List SFact := (deductionsN0622.reverse.map TopDeduction.fact) ++ initialN0622

theorem traceN0622_checked : topReplay initialN0622 deductionsN0622 = some signsN0622 := by
  decide +kernel

def assumptionsN0623 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0623 : List SFact := assumptionsN0623 ++ signsN0621

def deductionsN0623 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) true))]

def signsN0623 : List SFact := (deductionsN0623.reverse.map TopDeduction.fact) ++ initialN0623

theorem traceN0623_checked : topReplay initialN0623 deductionsN0623 = some signsN0623 := by
  decide +kernel

def assumptionsN0624 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0624 : List SFact := assumptionsN0624 ++ signsN0621

def deductionsN0624 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,0,3,5,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.via ⟨0,3,8,9,5,0⟩)]

def signsN0624 : List SFact := (deductionsN0624.reverse.map TopDeduction.fact) ++ initialN0624

theorem traceN0624_checked : topReplay initialN0624 deductionsN0624 = some signsN0624 := by
  decide +kernel

def assumptionsN0625 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0625 : List SFact := assumptionsN0625 ++ signsN0621

def deductionsN0625 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true))]

def signsN0625 : List SFact := (deductionsN0625.reverse.map TopDeduction.fact) ++ initialN0625

theorem traceN0625_checked : topReplay initialN0625 deductionsN0625 = some signsN0625 := by
  decide +kernel

def assumptionsN0626 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0626 : List SFact := assumptionsN0626 ++ signsN0621

def deductionsN0626 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,7) true)),
   .basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true))]

def signsN0626 : List SFact := (deductionsN0626.reverse.map TopDeduction.fact) ++ initialN0626

theorem traceN0626_checked : topReplay initialN0626 deductionsN0626 = some signsN0626 := by
  decide +kernel

def assumptionsN0627 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0627 : List SFact := assumptionsN0627 ++ signsN0621

def deductionsN0627 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,7) true)),
   .basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,7,1,6,0,5⟩)]

def signsN0627 : List SFact := (deductionsN0627.reverse.map TopDeduction.fact) ++ initialN0627

theorem traceN0627_checked : topReplay initialN0627 deductionsN0627 = some signsN0627 := by
  decide +kernel

def assumptionsN0628 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0628 : List SFact := assumptionsN0628 ++ signsN0620

def deductionsN0628 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false))]

def signsN0628 : List SFact := (deductionsN0628.reverse.map TopDeduction.fact) ++ initialN0628

theorem traceN0628_checked : topReplay initialN0628 deductionsN0628 = some signsN0628 := by
  decide +kernel

def assumptionsN0629 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0629 : List SFact := assumptionsN0629 ++ signsN0615

def deductionsN0629 : List TopDeduction :=
  [.basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨5,2,3,6,8⟩ (Bracket.fact (5,2,8) false)),
   .basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨8,0,2,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,2,5,6⟩ (Bracket.fact (8,0,5) true))]

def signsN0629 : List SFact := (deductionsN0629.reverse.map TopDeduction.fact) ++ initialN0629

theorem traceN0629_checked : topReplay initialN0629 deductionsN0629 = some signsN0629 := by
  decide +kernel

def assumptionsN0630 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0630 : List SFact := assumptionsN0630 ++ signsN0629

def deductionsN0630 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true))]

def signsN0630 : List SFact := (deductionsN0630.reverse.map TopDeduction.fact) ++ initialN0630

theorem traceN0630_checked : topReplay initialN0630 deductionsN0630 = some signsN0630 := by
  decide +kernel

def assumptionsN0631 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0631 : List SFact := assumptionsN0631 ++ signsN0630

def deductionsN0631 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) true))]

def signsN0631 : List SFact := (deductionsN0631.reverse.map TopDeduction.fact) ++ initialN0631

theorem traceN0631_checked : topReplay initialN0631 deductionsN0631 = some signsN0631 := by
  decide +kernel

def assumptionsN0632 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0632 : List SFact := assumptionsN0632 ++ signsN0630

def deductionsN0632 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,5,7,8⟩ (Bracket.fact (2,5,7) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) true))]

def signsN0632 : List SFact := (deductionsN0632.reverse.map TopDeduction.fact) ++ initialN0632

theorem traceN0632_checked : topReplay initialN0632 deductionsN0632 = some signsN0632 := by
  decide +kernel

def assumptionsN0633 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0633 : List SFact := assumptionsN0633 ++ signsN0630

def deductionsN0633 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,7) true)),
   .basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) true)),
   .basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,5,7,8⟩ (Bracket.fact (2,5,7) true)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true))]

def signsN0633 : List SFact := (deductionsN0633.reverse.map TopDeduction.fact) ++ initialN0633

theorem traceN0633_checked : topReplay initialN0633 deductionsN0633 = some signsN0633 := by
  decide +kernel

def assumptionsN0634 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0634 : List SFact := assumptionsN0634 ++ signsN0629

def deductionsN0634 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false))]

def signsN0634 : List SFact := (deductionsN0634.reverse.map TopDeduction.fact) ++ initialN0634

theorem traceN0634_checked : topReplay initialN0634 deductionsN0634 = some signsN0634 := by
  decide +kernel

def assumptionsN0635 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0635 : List SFact := assumptionsN0635 ++ signsN0629

def deductionsN0635 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,0,3,6,9⟩ (Bracket.fact (5,0,9) false)),
   .basic (.plucker ⟨5,2,3,6,9⟩ (Bracket.fact (5,2,9) false)),
   .basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) false))]

def signsN0635 : List SFact := (deductionsN0635.reverse.map TopDeduction.fact) ++ initialN0635

theorem traceN0635_checked : topReplay initialN0635 deductionsN0635 = some signsN0635 := by
  decide +kernel

def assumptionsN0636 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialN0636 : List SFact := assumptionsN0636 ++ signsN0543

def deductionsN0636 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,1,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,5,1,9⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,1,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.plucker ⟨8,2,5,1,9⟩ (Bracket.fact (8,2,5) false)),
   .basic (.plucker ⟨8,2,1,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,4,5,9⟩ (Bracket.fact (8,3,5) false)),
   .basic (.plucker ⟨8,3,5,1,6⟩ (Bracket.fact (8,5,6) true)),
   .basic (.plucker ⟨8,3,5,1,7⟩ (Bracket.fact (8,5,7) true)),
   .basic (.plucker ⟨8,3,5,7,9⟩ (Bracket.fact (8,7,9) true)),
   .basic (.plucker ⟨9,0,5,1,8⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,5,1,8⟩ (Bracket.fact (9,2,5) false)),
   .basic (.plucker ⟨9,3,4,5,8⟩ (Bracket.fact (9,3,5) false)),
   .basic (.plucker ⟨9,3,5,1,6⟩ (Bracket.fact (9,5,6) true)),
   .basic (.plucker ⟨9,3,5,1,7⟩ (Bracket.fact (9,5,7) true))]

def signsN0636 : List SFact := (deductionsN0636.reverse.map TopDeduction.fact) ++ initialN0636

theorem traceN0636_checked : topReplay initialN0636 deductionsN0636 = some signsN0636 := by
  decide +kernel

def assumptionsN0637 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialN0637 : List SFact := assumptionsN0637 ++ signsN0543

def deductionsN0637 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,1,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,1,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.plucker ⟨8,2,1,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) true))]

def signsN0637 : List SFact := (deductionsN0637.reverse.map TopDeduction.fact) ++ initialN0637

theorem traceN0637_checked : topReplay initialN0637 deductionsN0637 = some signsN0637 := by
  decide +kernel

def assumptionsN0638 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0638 : List SFact := assumptionsN0638 ++ signsN0637

def deductionsN0638 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨0,3,6,7,4,0⟩),
   .basic (.via ⟨3,4,6,9,4,0⟩),
   .basic (.via ⟨0,3,4,7,5,0⟩),
   .basic (.via ⟨0,3,4,9,5,0⟩)]

def signsN0638 : List SFact := (deductionsN0638.reverse.map TopDeduction.fact) ++ initialN0638

theorem traceN0638_checked : topReplay initialN0638 deductionsN0638 = some signsN0638 := by
  decide +kernel

def assumptionsN0639 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0639 : List SFact := assumptionsN0639 ++ signsN0637

def deductionsN0639 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨0,3,6,7,5,0⟩),
   .basic (.via ⟨3,4,8,9,5,0⟩)]

def signsN0639 : List SFact := (deductionsN0639.reverse.map TopDeduction.fact) ++ initialN0639

theorem traceN0639_checked : topReplay initialN0639 deductionsN0639 = some signsN0639 := by
  decide +kernel

def assumptionsN0640 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0640 : List SFact := assumptionsN0640 ++ signsN0637

def deductionsN0640 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false))]

def signsN0640 : List SFact := (deductionsN0640.reverse.map TopDeduction.fact) ++ initialN0640

theorem traceN0640_checked : topReplay initialN0640 deductionsN0640 = some signsN0640 := by
  decide +kernel

def assumptionsN0641 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0641 : List SFact := assumptionsN0641 ++ signsN0637

def deductionsN0641 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,8,9⟩ (Bracket.fact (0,6,9) false)),
   .basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true))]

def signsN0641 : List SFact := (deductionsN0641.reverse.map TopDeduction.fact) ++ initialN0641

theorem traceN0641_checked : topReplay initialN0641 deductionsN0641 = some signsN0641 := by
  decide +kernel

def assumptionsN0642 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0642 : List SFact := assumptionsN0642 ++ signsN0641

def deductionsN0642 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) false)),
   .basic (.plucker ⟨8,2,4,5,1⟩ (Bracket.fact (8,2,5) false)),
   .basic (.via ⟨3,4,7,9,4,0⟩),
   .basic (.via ⟨0,3,4,9,5,0⟩),
   .basic (.via ⟨3,4,7,9,4,2⟩),
   .basic (.via ⟨2,3,4,9,5,2⟩)]

def signsN0642 : List SFact := (deductionsN0642.reverse.map TopDeduction.fact) ++ initialN0642

theorem traceN0642_checked : topReplay initialN0642 deductionsN0642 = some signsN0642 := by
  decide +kernel

def assumptionsN0643 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0643 : List SFact := assumptionsN0643 ++ signsN0641

def deductionsN0643 : List TopDeduction :=
  [.basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,5,1,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,5,1,7⟩ (Bracket.fact (8,2,5) false)),
   .basic (.via ⟨3,4,8,9,5,0⟩),
   .basic (.via ⟨3,4,8,9,5,2⟩)]

def signsN0643 : List SFact := (deductionsN0643.reverse.map TopDeduction.fact) ++ initialN0643

theorem traceN0643_checked : topReplay initialN0643 deductionsN0643 = some signsN0643 := by
  decide +kernel

def assumptionsN0644 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0644 : List SFact := assumptionsN0644 ++ signsN0641

def deductionsN0644 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false))]

def signsN0644 : List SFact := (deductionsN0644.reverse.map TopDeduction.fact) ++ initialN0644

theorem traceN0644_checked : topReplay initialN0644 deductionsN0644 = some signsN0644 := by
  decide +kernel

def assumptionsN0645 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0645 : List SFact := assumptionsN0645 ++ signsN0641

def deductionsN0645 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨3,4,7,9,4,0⟩),
   .basic (.via ⟨0,3,4,9,5,0⟩)]

def signsN0645 : List SFact := (deductionsN0645.reverse.map TopDeduction.fact) ++ initialN0645

theorem traceN0645_checked : topReplay initialN0645 deductionsN0645 = some signsN0645 := by
  decide +kernel

def assumptionsN0646 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0646 : List SFact := assumptionsN0646 ++ signsN0641

def deductionsN0646 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,5,1,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.via ⟨3,4,8,9,5,0⟩)]

def signsN0646 : List SFact := (deductionsN0646.reverse.map TopDeduction.fact) ++ initialN0646

theorem traceN0646_checked : topReplay initialN0646 deductionsN0646 = some signsN0646 := by
  decide +kernel

def assumptionsN0647 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0647 : List SFact := assumptionsN0647 ++ signsN0641

def deductionsN0647 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true))]

def signsN0647 : List SFact := (deductionsN0647.reverse.map TopDeduction.fact) ++ initialN0647

theorem traceN0647_checked : topReplay initialN0647 deductionsN0647 = some signsN0647 := by
  decide +kernel

def assumptionsN0648 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0648 : List SFact := assumptionsN0648 ++ signsN0641

def deductionsN0648 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true))]

def signsN0648 : List SFact := (deductionsN0648.reverse.map TopDeduction.fact) ++ initialN0648

theorem traceN0648_checked : topReplay initialN0648 deductionsN0648 = some signsN0648 := by
  decide +kernel

def assumptionsN0649 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0649 : List SFact := assumptionsN0649 ++ signsN0641

def deductionsN0649 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.via ⟨0,7,1,6,0,4⟩)]

def signsN0649 : List SFact := (deductionsN0649.reverse.map TopDeduction.fact) ++ initialN0649

theorem traceN0649_checked : topReplay initialN0649 deductionsN0649 = some signsN0649 := by
  decide +kernel

def assumptionsN0650 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0650 : List SFact := assumptionsN0650 ++ signsN0641

def deductionsN0650 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,7,1,6,0,4⟩),
   .basic (.via ⟨0,7,1,6,0,5⟩)]

def signsN0650 : List SFact := (deductionsN0650.reverse.map TopDeduction.fact) ++ initialN0650

theorem traceN0650_checked : topReplay initialN0650 deductionsN0650 = some signsN0650 := by
  decide +kernel

def assumptionsN0651 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0651 : List SFact := assumptionsN0651 ++ signsN0637

def deductionsN0651 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,8,9⟩ (Bracket.fact (0,6,9) false)),
   .basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨8,0,2,4,6⟩ (Bracket.fact (8,0,4) true))]

def signsN0651 : List SFact := (deductionsN0651.reverse.map TopDeduction.fact) ++ initialN0651

theorem traceN0651_checked : topReplay initialN0651 deductionsN0651 = some signsN0651 := by
  decide +kernel

def assumptionsN0652 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0652 : List SFact := assumptionsN0652 ++ signsN0651

def deductionsN0652 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true))]

def signsN0652 : List SFact := (deductionsN0652.reverse.map TopDeduction.fact) ++ initialN0652

theorem traceN0652_checked : topReplay initialN0652 deductionsN0652 = some signsN0652 := by
  decide +kernel

def assumptionsN0653 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0653 : List SFact := assumptionsN0653 ++ signsN0652

def deductionsN0653 : List TopDeduction :=
  [.basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,4,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,4,5,7⟩ (Bracket.fact (8,2,5) false)),
   .basic (.via ⟨3,4,8,9,5,0⟩),
   .basic (.via ⟨3,4,8,9,5,2⟩)]

def signsN0653 : List SFact := (deductionsN0653.reverse.map TopDeduction.fact) ++ initialN0653

theorem traceN0653_checked : topReplay initialN0653 deductionsN0653 = some signsN0653 := by
  decide +kernel

def assumptionsN0654 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0654 : List SFact := assumptionsN0654 ++ signsN0652

def deductionsN0654 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false))]

def signsN0654 : List SFact := (deductionsN0654.reverse.map TopDeduction.fact) ++ initialN0654

theorem traceN0654_checked : topReplay initialN0654 deductionsN0654 = some signsN0654 := by
  decide +kernel

def assumptionsN0655 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0655 : List SFact := assumptionsN0655 ++ signsN0654

def deductionsN0655 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) false)),
   .basic (.plucker ⟨9,2,4,5,1⟩ (Bracket.fact (9,2,5) false))]

def signsN0655 : List SFact := (deductionsN0655.reverse.map TopDeduction.fact) ++ initialN0655

theorem traceN0655_checked : topReplay initialN0655 deductionsN0655 = some signsN0655 := by
  decide +kernel

def assumptionsN0656 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0656 : List SFact := assumptionsN0656 ++ signsN0654

def deductionsN0656 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨9,0,5,1,7⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,5,1,7⟩ (Bracket.fact (9,2,5) false))]

def signsN0656 : List SFact := (deductionsN0656.reverse.map TopDeduction.fact) ++ initialN0656

theorem traceN0656_checked : topReplay initialN0656 deductionsN0656 = some signsN0656 := by
  decide +kernel

def assumptionsN0657 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0657 : List SFact := assumptionsN0657 ++ signsN0654

def deductionsN0657 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,3,9) false))]

def signsN0657 : List SFact := (deductionsN0657.reverse.map TopDeduction.fact) ++ initialN0657

theorem traceN0657_checked : topReplay initialN0657 deductionsN0657 = some signsN0657 := by
  decide +kernel

def assumptionsN0658 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0658 : List SFact := assumptionsN0658 ++ signsN0654

def deductionsN0658 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false))]

def signsN0658 : List SFact := (deductionsN0658.reverse.map TopDeduction.fact) ++ initialN0658

theorem traceN0658_checked : topReplay initialN0658 deductionsN0658 = some signsN0658 := by
  decide +kernel

def assumptionsN0659 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0659 : List SFact := assumptionsN0659 ++ signsN0654

def deductionsN0659 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨9,0,5,1,7⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true))]

def signsN0659 : List SFact := (deductionsN0659.reverse.map TopDeduction.fact) ++ initialN0659

theorem traceN0659_checked : topReplay initialN0659 deductionsN0659 = some signsN0659 := by
  decide +kernel

def assumptionsN0660 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0660 : List SFact := assumptionsN0660 ++ signsN0654

def deductionsN0660 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,7⟩ (Bracket.fact (9,2,5) true)),
   .basic (.via ⟨5,1,7,8,2,5⟩)]

def signsN0660 : List SFact := (deductionsN0660.reverse.map TopDeduction.fact) ++ initialN0660

theorem traceN0660_checked : topReplay initialN0660 deductionsN0660 = some signsN0660 := by
  decide +kernel

def assumptionsN0661 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0661 : List SFact := assumptionsN0661 ++ signsN0654

def deductionsN0661 : List TopDeduction := []

def signsN0661 : List SFact := (deductionsN0661.reverse.map TopDeduction.fact) ++ initialN0661

theorem traceN0661_checked : topReplay initialN0661 deductionsN0661 = some signsN0661 := by
  decide +kernel

def assumptionsN0662 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0662 : List SFact := assumptionsN0662 ++ signsN0654

def deductionsN0662 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true))]

def signsN0662 : List SFact := (deductionsN0662.reverse.map TopDeduction.fact) ++ initialN0662

theorem traceN0662_checked : topReplay initialN0662 deductionsN0662 = some signsN0662 := by
  decide +kernel

def assumptionsN0663 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0663 : List SFact := assumptionsN0663 ++ signsN0654

def deductionsN0663 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,0,3,5,7⟩ (Bracket.fact (9,0,5) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,7⟩ (Bracket.fact (9,2,5) true)),
   .basic (.via ⟨0,7,1,6,0,5⟩),
   .basic (.via ⟨5,1,7,8,0,5⟩),
   .basic (.via ⟨0,5,1,8,2,5⟩)]

def signsN0663 : List SFact := (deductionsN0663.reverse.map TopDeduction.fact) ++ initialN0663

theorem traceN0663_checked : topReplay initialN0663 deductionsN0663 = some signsN0663 := by
  decide +kernel

def assumptionsN0664 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0664 : List SFact := assumptionsN0664 ++ signsN0652

def deductionsN0664 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨8,0,4,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨3,4,8,9,5,0⟩)]

def signsN0664 : List SFact := (deductionsN0664.reverse.map TopDeduction.fact) ++ initialN0664

theorem traceN0664_checked : topReplay initialN0664 deductionsN0664 = some signsN0664 := by
  decide +kernel

def assumptionsN0665 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0665 : List SFact := assumptionsN0665 ++ signsN0652

def deductionsN0665 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true))]

def signsN0665 : List SFact := (deductionsN0665.reverse.map TopDeduction.fact) ++ initialN0665

theorem traceN0665_checked : topReplay initialN0665 deductionsN0665 = some signsN0665 := by
  decide +kernel

def assumptionsN0666 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0666 : List SFact := assumptionsN0666 ++ signsN0652

def deductionsN0666 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,7) true)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true))]

def signsN0666 : List SFact := (deductionsN0666.reverse.map TopDeduction.fact) ++ initialN0666

theorem traceN0666_checked : topReplay initialN0666 deductionsN0666 = some signsN0666 := by
  decide +kernel

def assumptionsN0667 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0667 : List SFact := assumptionsN0667 ++ signsN0652

def deductionsN0667 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,7) true)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,7,1,6,0,5⟩)]

def signsN0667 : List SFact := (deductionsN0667.reverse.map TopDeduction.fact) ++ initialN0667

theorem traceN0667_checked : topReplay initialN0667 deductionsN0667 = some signsN0667 := by
  decide +kernel

def assumptionsN0668 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0668 : List SFact := assumptionsN0668 ++ signsN0651

def deductionsN0668 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false))]

def signsN0668 : List SFact := (deductionsN0668.reverse.map TopDeduction.fact) ++ initialN0668

theorem traceN0668_checked : topReplay initialN0668 deductionsN0668 = some signsN0668 := by
  decide +kernel

def assumptionsN0669 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0669 : List SFact := assumptionsN0669 ++ signsN0637

def deductionsN0669 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,8,9⟩ (Bracket.fact (0,6,9) false)),
   .basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨8,0,2,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,2,5,6⟩ (Bracket.fact (8,0,5) true))]

def signsN0669 : List SFact := (deductionsN0669.reverse.map TopDeduction.fact) ++ initialN0669

theorem traceN0669_checked : topReplay initialN0669 deductionsN0669 = some signsN0669 := by
  decide +kernel

def assumptionsN0670 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0670 : List SFact := assumptionsN0670 ++ signsN0669

def deductionsN0670 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true))]

def signsN0670 : List SFact := (deductionsN0670.reverse.map TopDeduction.fact) ++ initialN0670

theorem traceN0670_checked : topReplay initialN0670 deductionsN0670 = some signsN0670 := by
  decide +kernel

def assumptionsN0671 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0671 : List SFact := assumptionsN0671 ++ signsN0670

def deductionsN0671 : List TopDeduction := []

def signsN0671 : List SFact := (deductionsN0671.reverse.map TopDeduction.fact) ++ initialN0671

theorem traceN0671_checked : topReplay initialN0671 deductionsN0671 = some signsN0671 := by
  decide +kernel

def assumptionsN0672 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0672 : List SFact := assumptionsN0672 ++ signsN0671

def deductionsN0672 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) false)),
   .basic (.plucker ⟨9,2,4,5,1⟩ (Bracket.fact (9,2,5) false))]

def signsN0672 : List SFact := (deductionsN0672.reverse.map TopDeduction.fact) ++ initialN0672

theorem traceN0672_checked : topReplay initialN0672 deductionsN0672 = some signsN0672 := by
  decide +kernel

def assumptionsN0673 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0673 : List SFact := assumptionsN0673 ++ signsN0671

def deductionsN0673 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨9,0,5,1,7⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,5,1,7⟩ (Bracket.fact (9,2,5) false))]

def signsN0673 : List SFact := (deductionsN0673.reverse.map TopDeduction.fact) ++ initialN0673

theorem traceN0673_checked : topReplay initialN0673 deductionsN0673 = some signsN0673 := by
  decide +kernel

def assumptionsN0674 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0674 : List SFact := assumptionsN0674 ++ signsN0671

def deductionsN0674 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,3,9) false))]

def signsN0674 : List SFact := (deductionsN0674.reverse.map TopDeduction.fact) ++ initialN0674

theorem traceN0674_checked : topReplay initialN0674 deductionsN0674 = some signsN0674 := by
  decide +kernel

def assumptionsN0675 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0675 : List SFact := assumptionsN0675 ++ signsN0671

def deductionsN0675 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false))]

def signsN0675 : List SFact := (deductionsN0675.reverse.map TopDeduction.fact) ++ initialN0675

theorem traceN0675_checked : topReplay initialN0675 deductionsN0675 = some signsN0675 := by
  decide +kernel

def assumptionsN0676 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0676 : List SFact := assumptionsN0676 ++ signsN0671

def deductionsN0676 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨9,0,5,1,7⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true))]

def signsN0676 : List SFact := (deductionsN0676.reverse.map TopDeduction.fact) ++ initialN0676

theorem traceN0676_checked : topReplay initialN0676 deductionsN0676 = some signsN0676 := by
  decide +kernel

def assumptionsN0677 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0677 : List SFact := assumptionsN0677 ++ signsN0671

def deductionsN0677 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,7⟩ (Bracket.fact (9,2,5) true))]

def signsN0677 : List SFact := (deductionsN0677.reverse.map TopDeduction.fact) ++ initialN0677

theorem traceN0677_checked : topReplay initialN0677 deductionsN0677 = some signsN0677 := by
  decide +kernel

def assumptionsN0678 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0678 : List SFact := assumptionsN0678 ++ signsN0671

def deductionsN0678 : List TopDeduction := []

def signsN0678 : List SFact := (deductionsN0678.reverse.map TopDeduction.fact) ++ initialN0678

theorem traceN0678_checked : topReplay initialN0678 deductionsN0678 = some signsN0678 := by
  decide +kernel

def assumptionsN0679 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0679 : List SFact := assumptionsN0679 ++ signsN0671

def deductionsN0679 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true))]

def signsN0679 : List SFact := (deductionsN0679.reverse.map TopDeduction.fact) ++ initialN0679

theorem traceN0679_checked : topReplay initialN0679 deductionsN0679 = some signsN0679 := by
  decide +kernel

def assumptionsN0680 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0680 : List SFact := assumptionsN0680 ++ signsN0671

def deductionsN0680 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,0,3,5,7⟩ (Bracket.fact (9,0,5) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,7⟩ (Bracket.fact (9,2,5) true))]

def signsN0680 : List SFact := (deductionsN0680.reverse.map TopDeduction.fact) ++ initialN0680

theorem traceN0680_checked : topReplay initialN0680 deductionsN0680 = some signsN0680 := by
  decide +kernel

def assumptionsN0681 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0681 : List SFact := assumptionsN0681 ++ signsN0670

def deductionsN0681 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,5,7,8⟩ (Bracket.fact (2,5,7) true)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false))]

def signsN0681 : List SFact := (deductionsN0681.reverse.map TopDeduction.fact) ++ initialN0681

theorem traceN0681_checked : topReplay initialN0681 deductionsN0681 = some signsN0681 := by
  decide +kernel

def assumptionsN0682 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0682 : List SFact := assumptionsN0682 ++ signsN0670

def deductionsN0682 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,7) true)),
   .basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) true)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,5,7,8⟩ (Bracket.fact (2,5,7) true)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false))]

def signsN0682 : List SFact := (deductionsN0682.reverse.map TopDeduction.fact) ++ initialN0682

theorem traceN0682_checked : topReplay initialN0682 deductionsN0682 = some signsN0682 := by
  decide +kernel

def assumptionsN0683 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0683 : List SFact := assumptionsN0683 ++ signsN0669

def deductionsN0683 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false))]

def signsN0683 : List SFact := (deductionsN0683.reverse.map TopDeduction.fact) ++ initialN0683

theorem traceN0683_checked : topReplay initialN0683 deductionsN0683 = some signsN0683 := by
  decide +kernel

def assumptionsN0684 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0684 : List SFact := assumptionsN0684 ++ signsN0669

def deductionsN0684 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,0,4,6,9⟩ (Bracket.fact (5,0,9) false)),
   .basic (.plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,2,9) false)),
   .basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) false))]

def signsN0684 : List SFact := (deductionsN0684.reverse.map TopDeduction.fact) ++ initialN0684

theorem traceN0684_checked : topReplay initialN0684 deductionsN0684 = some signsN0684 := by
  decide +kernel

def assumptionsN0685 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialN0685 : List SFact := assumptionsN0685 ++ signsN0543

def deductionsN0685 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,1,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,1,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.plucker ⟨8,2,1,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,4,1,9⟩ (Bracket.fact (8,4,1) false)),
   .basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,4,6) false)),
   .basic (.plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) true)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,0,4,1,8⟩ (Bracket.fact (9,4,1) false)),
   .basic (.plucker ⟨9,2,3,4,1⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,4,1,6⟩ (Bracket.fact (9,4,6) false)),
   .basic (.plucker ⟨9,3,4,1,7⟩ (Bracket.fact (9,4,7) false)),
   .basic (.via ⟨4,5,1,8,0,4⟩),
   .basic (.via ⟨4,5,1,8,2,4⟩),
   .basic (.via ⟨1,0,3,7,4,8⟩)]

def signsN0685 : List SFact := (deductionsN0685.reverse.map TopDeduction.fact) ++ initialN0685

theorem traceN0685_checked : topReplay initialN0685 deductionsN0685 = some signsN0685 := by
  decide +kernel

end Heilbronn.Ten.SixBoundary.ExactHull
