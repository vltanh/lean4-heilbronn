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

def assumptionsN0410 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialN0410 : List SFact := assumptionsN0410 ++ startingSigns true

def deductionsN0410 : List TopDeduction :=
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
   .basic (.plucker ⟨6,2,3,1,9⟩ (Bracket.fact (6,2,9) true))]

def signsN0410 : List SFact := (deductionsN0410.reverse.map TopDeduction.fact) ++ initialN0410

theorem traceN0410_checked : topReplay initialN0410 deductionsN0410 = some signsN0410 := by
  decide +kernel

def assumptionsN0411 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialN0411 : List SFact := assumptionsN0411 ++ signsN0410

def deductionsN0411 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,1,9⟩ (Bracket.fact (8,4,1) true)),
   .basic (.plucker ⟨9,3,4,1,8⟩ (Bracket.fact (9,4,1) true))]

def signsN0411 : List SFact := (deductionsN0411.reverse.map TopDeduction.fact) ++ initialN0411

theorem traceN0411_checked : topReplay initialN0411 deductionsN0411 = some signsN0411 := by
  decide +kernel

def assumptionsN0412 : List SFact := [Bracket.fact (6,7,8) true]

def initialN0412 : List SFact := assumptionsN0412 ++ signsN0411

def deductionsN0412 : List TopDeduction := []

def signsN0412 : List SFact := (deductionsN0412.reverse.map TopDeduction.fact) ++ initialN0412

theorem traceN0412_checked : topReplay initialN0412 deductionsN0412 = some signsN0412 := by
  decide +kernel

def assumptionsN0413 : List SFact := [Bracket.fact (6,7,9) true]

def initialN0413 : List SFact := assumptionsN0413 ++ signsN0412

def deductionsN0413 : List TopDeduction := []

def signsN0413 : List SFact := (deductionsN0413.reverse.map TopDeduction.fact) ++ initialN0413

theorem traceN0413_checked : topReplay initialN0413 deductionsN0413 = some signsN0413 := by
  decide +kernel

def assumptionsN0414 : List SFact := [Bracket.fact (6,8,9) true]

def initialN0414 : List SFact := assumptionsN0414 ++ signsN0413

def deductionsN0414 : List TopDeduction :=
  [.basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) false))]

def signsN0414 : List SFact := (deductionsN0414.reverse.map TopDeduction.fact) ++ initialN0414

theorem traceN0414_checked : topReplay initialN0414 deductionsN0414 = some signsN0414 := by
  decide +kernel

def assumptionsN0415 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0415 : List SFact := assumptionsN0415 ++ signsN0414

def deductionsN0415 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨0,3,8,7,4,0⟩),
   .basic (.via ⟨0,3,4,7,5,0⟩)]

def signsN0415 : List SFact := (deductionsN0415.reverse.map TopDeduction.fact) ++ initialN0415

theorem traceN0415_checked : topReplay initialN0415 deductionsN0415 = some signsN0415 := by
  decide +kernel

def assumptionsN0416 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0416 : List SFact := assumptionsN0416 ++ signsN0414

def deductionsN0416 : List TopDeduction :=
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
   .basic (.via ⟨0,3,8,7,5,0⟩)]

def signsN0416 : List SFact := (deductionsN0416.reverse.map TopDeduction.fact) ++ initialN0416

theorem traceN0416_checked : topReplay initialN0416 deductionsN0416 = some signsN0416 := by
  decide +kernel

def assumptionsN0417 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0417 : List SFact := assumptionsN0417 ++ signsN0414

def deductionsN0417 : List TopDeduction :=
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

def signsN0417 : List SFact := (deductionsN0417.reverse.map TopDeduction.fact) ++ initialN0417

theorem traceN0417_checked : topReplay initialN0417 deductionsN0417 = some signsN0417 := by
  decide +kernel

def assumptionsN0418 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0418 : List SFact := assumptionsN0418 ++ signsN0414

def deductionsN0418 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,2,6,9⟩ (Bracket.fact (8,0,9) false))]

def signsN0418 : List SFact := (deductionsN0418.reverse.map TopDeduction.fact) ++ initialN0418

theorem traceN0418_checked : topReplay initialN0418 deductionsN0418 = some signsN0418 := by
  decide +kernel

def assumptionsN0419 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0419 : List SFact := assumptionsN0419 ++ signsN0418

def deductionsN0419 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) true)),
   .basic (.plucker ⟨6,0,2,4,9⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false)),
   .basic (.via ⟨0,3,9,7,4,0⟩),
   .basic (.via ⟨3,4,6,8,4,0⟩),
   .basic (.via ⟨0,3,4,7,5,0⟩),
   .basic (.via ⟨0,3,4,8,5,0⟩)]

def signsN0419 : List SFact := (deductionsN0419.reverse.map TopDeduction.fact) ++ initialN0419

theorem traceN0419_checked : topReplay initialN0419 deductionsN0419 = some signsN0419 := by
  decide +kernel

def assumptionsN0420 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0420 : List SFact := assumptionsN0420 ++ signsN0418

def deductionsN0420 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) true)),
   .basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨9,0,5,1,6⟩ (Bracket.fact (9,0,5) false)),
   .basic (.via ⟨0,3,9,7,5,0⟩),
   .basic (.via ⟨3,4,6,8,5,0⟩)]

def signsN0420 : List SFact := (deductionsN0420.reverse.map TopDeduction.fact) ++ initialN0420

theorem traceN0420_checked : topReplay initialN0420 deductionsN0420 = some signsN0420 := by
  decide +kernel

def assumptionsN0421 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0421 : List SFact := assumptionsN0421 ++ signsN0418

def deductionsN0421 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) true)),
   .basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,2,9) false)),
   .basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) false))]

def signsN0421 : List SFact := (deductionsN0421.reverse.map TopDeduction.fact) ++ initialN0421

theorem traceN0421_checked : topReplay initialN0421 deductionsN0421 = some signsN0421 := by
  decide +kernel

def assumptionsN0422 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0422 : List SFact := assumptionsN0422 ++ signsN0418

def deductionsN0422 : List TopDeduction := []

def signsN0422 : List SFact := (deductionsN0422.reverse.map TopDeduction.fact) ++ initialN0422

theorem traceN0422_checked : topReplay initialN0422 deductionsN0422 = some signsN0422 := by
  decide +kernel

def assumptionsN0423 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0423 : List SFact := assumptionsN0423 ++ signsN0418

def deductionsN0423 : List TopDeduction :=
  [.basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨6,0,2,4,9⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨9,0,2,4,6⟩ (Bracket.fact (9,0,4) true))]

def signsN0423 : List SFact := (deductionsN0423.reverse.map TopDeduction.fact) ++ initialN0423

theorem traceN0423_checked : topReplay initialN0423 deductionsN0423 = some signsN0423 := by
  decide +kernel

def assumptionsN0424 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0424 : List SFact := assumptionsN0424 ++ signsN0423

def deductionsN0424 : List TopDeduction :=
  [.basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨9,0,4,5,7⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,4,5,7⟩ (Bracket.fact (9,2,5) false)),
   .basic (.via ⟨3,4,9,8,5,0⟩),
   .basic (.via ⟨3,4,9,8,5,2⟩)]

def signsN0424 : List SFact := (deductionsN0424.reverse.map TopDeduction.fact) ++ initialN0424

theorem traceN0424_checked : topReplay initialN0424 deductionsN0424 = some signsN0424 := by
  decide +kernel

def assumptionsN0425 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0425 : List SFact := assumptionsN0425 ++ signsN0423

def deductionsN0425 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,3,9) false))]

def signsN0425 : List SFact := (deductionsN0425.reverse.map TopDeduction.fact) ++ initialN0425

theorem traceN0425_checked : topReplay initialN0425 deductionsN0425 = some signsN0425 := by
  decide +kernel

def assumptionsN0426 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0426 : List SFact := assumptionsN0426 ++ signsN0425

def deductionsN0426 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) false)),
   .basic (.plucker ⟨8,2,4,5,1⟩ (Bracket.fact (8,2,5) false))]

def signsN0426 : List SFact := (deductionsN0426.reverse.map TopDeduction.fact) ++ initialN0426

theorem traceN0426_checked : topReplay initialN0426 deductionsN0426 = some signsN0426 := by
  decide +kernel

def assumptionsN0427 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0427 : List SFact := assumptionsN0427 ++ signsN0425

def deductionsN0427 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,5,1,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,5,1,7⟩ (Bracket.fact (8,2,5) false))]

def signsN0427 : List SFact := (deductionsN0427.reverse.map TopDeduction.fact) ++ initialN0427

theorem traceN0427_checked : topReplay initialN0427 deductionsN0427 = some signsN0427 := by
  decide +kernel

def assumptionsN0428 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0428 : List SFact := assumptionsN0428 ++ signsN0425

def deductionsN0428 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false))]

def signsN0428 : List SFact := (deductionsN0428.reverse.map TopDeduction.fact) ++ initialN0428

theorem traceN0428_checked : topReplay initialN0428 deductionsN0428 = some signsN0428 := by
  decide +kernel

def assumptionsN0429 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0429 : List SFact := assumptionsN0429 ++ signsN0425

def deductionsN0429 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false))]

def signsN0429 : List SFact := (deductionsN0429.reverse.map TopDeduction.fact) ++ initialN0429

theorem traceN0429_checked : topReplay initialN0429 deductionsN0429 = some signsN0429 := by
  decide +kernel

def assumptionsN0430 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0430 : List SFact := assumptionsN0430 ++ signsN0425

def deductionsN0430 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,5,1,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true))]

def signsN0430 : List SFact := (deductionsN0430.reverse.map TopDeduction.fact) ++ initialN0430

theorem traceN0430_checked : topReplay initialN0430 deductionsN0430 = some signsN0430 := by
  decide +kernel

def assumptionsN0431 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0431 : List SFact := assumptionsN0431 ++ signsN0425

def deductionsN0431 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,8,1,9,2,5⟩)]

def signsN0431 : List SFact := (deductionsN0431.reverse.map TopDeduction.fact) ++ initialN0431

theorem traceN0431_checked : topReplay initialN0431 deductionsN0431 = some signsN0431 := by
  decide +kernel

def assumptionsN0432 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0432 : List SFact := assumptionsN0432 ++ signsN0425

def deductionsN0432 : List TopDeduction := []

def signsN0432 : List SFact := (deductionsN0432.reverse.map TopDeduction.fact) ++ initialN0432

theorem traceN0432_checked : topReplay initialN0432 deductionsN0432 = some signsN0432 := by
  decide +kernel

def assumptionsN0433 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0433 : List SFact := assumptionsN0433 ++ signsN0425

def deductionsN0433 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true))]

def signsN0433 : List SFact := (deductionsN0433.reverse.map TopDeduction.fact) ++ initialN0433

theorem traceN0433_checked : topReplay initialN0433 deductionsN0433 = some signsN0433 := by
  decide +kernel

def assumptionsN0434 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0434 : List SFact := assumptionsN0434 ++ signsN0425

def deductionsN0434 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,7,1,6,0,5⟩),
   .basic (.via ⟨0,8,1,9,0,5⟩),
   .basic (.via ⟨0,5,1,9,2,5⟩)]

def signsN0434 : List SFact := (deductionsN0434.reverse.map TopDeduction.fact) ++ initialN0434

theorem traceN0434_checked : topReplay initialN0434 deductionsN0434 = some signsN0434 := by
  decide +kernel

def assumptionsN0435 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0435 : List SFact := assumptionsN0435 ++ signsN0423

def deductionsN0435 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨9,0,4,5,7⟩ (Bracket.fact (9,0,5) false)),
   .basic (.via ⟨3,4,9,8,5,0⟩)]

def signsN0435 : List SFact := (deductionsN0435.reverse.map TopDeduction.fact) ++ initialN0435

theorem traceN0435_checked : topReplay initialN0435 deductionsN0435 = some signsN0435 := by
  decide +kernel

def assumptionsN0436 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0436 : List SFact := assumptionsN0436 ++ signsN0423

def deductionsN0436 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨9,2,3,5,7⟩ (Bracket.fact (9,2,5) true))]

def signsN0436 : List SFact := (deductionsN0436.reverse.map TopDeduction.fact) ++ initialN0436

theorem traceN0436_checked : topReplay initialN0436 deductionsN0436 = some signsN0436 := by
  decide +kernel

def assumptionsN0437 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0437 : List SFact := assumptionsN0437 ++ signsN0423

def deductionsN0437 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,9⟩ (Bracket.fact (0,4,7) true)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,8) true))]

def signsN0437 : List SFact := (deductionsN0437.reverse.map TopDeduction.fact) ++ initialN0437

theorem traceN0437_checked : topReplay initialN0437 deductionsN0437 = some signsN0437 := by
  decide +kernel

def assumptionsN0438 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0438 : List SFact := assumptionsN0438 ++ signsN0423

def deductionsN0438 : List TopDeduction :=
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

def signsN0438 : List SFact := (deductionsN0438.reverse.map TopDeduction.fact) ++ initialN0438

theorem traceN0438_checked : topReplay initialN0438 deductionsN0438 = some signsN0438 := by
  decide +kernel

def assumptionsN0439 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0439 : List SFact := assumptionsN0439 ++ signsN0418

def deductionsN0439 : List TopDeduction :=
  [.basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,2,9) false)),
   .basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) false)),
   .basic (.plucker ⟨6,0,2,4,9⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨9,0,2,4,6⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,0,2,5,6⟩ (Bracket.fact (9,0,5) true))]

def signsN0439 : List SFact := (deductionsN0439.reverse.map TopDeduction.fact) ++ initialN0439

theorem traceN0439_checked : topReplay initialN0439 deductionsN0439 = some signsN0439 := by
  decide +kernel

def assumptionsN0440 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0440 : List SFact := assumptionsN0440 ++ signsN0414

def deductionsN0440 : List TopDeduction :=
  [.basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,2,3,8,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,2,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨8,0,2,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,2,4,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.via ⟨0,8,1,9,0,4⟩)]

def signsN0440 : List SFact := (deductionsN0440.reverse.map TopDeduction.fact) ++ initialN0440

theorem traceN0440_checked : topReplay initialN0440 deductionsN0440 = some signsN0440 := by
  decide +kernel

def assumptionsN0441 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0441 : List SFact := assumptionsN0441 ++ signsN0414

def deductionsN0441 : List TopDeduction :=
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

def signsN0441 : List SFact := (deductionsN0441.reverse.map TopDeduction.fact) ++ initialN0441

theorem traceN0441_checked : topReplay initialN0441 deductionsN0441 = some signsN0441 := by
  decide +kernel

def assumptionsN0442 : List SFact := [Bracket.fact (6,8,9) false]

def initialN0442 : List SFact := assumptionsN0442 ++ signsN0413

def deductionsN0442 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,4,6) true)),
   .basic (.plucker ⟨8,4,5,1,6⟩ (Bracket.fact (8,5,6) true)),
   .basic (.plucker ⟨9,3,4,6,8⟩ (Bracket.fact (9,4,6) true)),
   .basic (.plucker ⟨9,4,5,1,6⟩ (Bracket.fact (9,5,6) true))]

def signsN0442 : List SFact := (deductionsN0442.reverse.map TopDeduction.fact) ++ initialN0442

theorem traceN0442_checked : topReplay initialN0442 deductionsN0442 = some signsN0442 := by
  decide +kernel

def assumptionsN0443 : List SFact := [Bracket.fact (6,7,9) false]

def initialN0443 : List SFact := assumptionsN0443 ++ signsN0412

def deductionsN0443 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,2,4,7,9⟩ (Bracket.fact (6,4,9) false)),
   .basic (.plucker ⟨6,2,5,7,9⟩ (Bracket.fact (6,5,9) false)),
   .basic (.plucker ⟨6,2,7,8,9⟩ (Bracket.fact (6,8,9) false)),
   .basic (.plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨7,3,4,6,9⟩ (Bracket.fact (7,4,9) false)),
   .basic (.plucker ⟨7,3,5,6,9⟩ (Bracket.fact (7,5,9) false)),
   .basic (.plucker ⟨7,3,6,8,9⟩ (Bracket.fact (7,8,9) false)),
   .basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,4,6) true)),
   .basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,4,7) true)),
   .basic (.plucker ⟨8,4,5,1,6⟩ (Bracket.fact (8,5,6) true)),
   .basic (.plucker ⟨8,4,5,1,7⟩ (Bracket.fact (8,5,7) true))]

def signsN0443 : List SFact := (deductionsN0443.reverse.map TopDeduction.fact) ++ initialN0443

theorem traceN0443_checked : topReplay initialN0443 deductionsN0443 = some signsN0443 := by
  decide +kernel

def assumptionsN0444 : List SFact := [Bracket.fact (6,7,8) false]

def initialN0444 : List SFact := assumptionsN0444 ++ signsN0411

def deductionsN0444 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,0,8) true)),
   .basic (.plucker ⟨6,2,4,7,8⟩ (Bracket.fact (6,4,8) false)),
   .basic (.plucker ⟨6,2,5,7,8⟩ (Bracket.fact (6,5,8) false)),
   .basic (.plucker ⟨7,0,3,6,8⟩ (Bracket.fact (7,0,8) true)),
   .basic (.plucker ⟨7,2,3,6,8⟩ (Bracket.fact (7,2,8) true)),
   .basic (.plucker ⟨7,3,4,6,8⟩ (Bracket.fact (7,4,8) false)),
   .basic (.plucker ⟨7,3,5,6,8⟩ (Bracket.fact (7,5,8) false))]

def signsN0444 : List SFact := (deductionsN0444.reverse.map TopDeduction.fact) ++ initialN0444

theorem traceN0444_checked : topReplay initialN0444 deductionsN0444 = some signsN0444 := by
  decide +kernel

def assumptionsN0445 : List SFact := [Bracket.fact (6,7,9) true]

def initialN0445 : List SFact := assumptionsN0445 ++ signsN0444

def deductionsN0445 : List TopDeduction :=
  [.basic (.plucker ⟨6,2,7,8,9⟩ (Bracket.fact (6,8,9) true)),
   .basic (.plucker ⟨7,3,6,8,9⟩ (Bracket.fact (7,8,9) true)),
   .basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false))]

def signsN0445 : List SFact := (deductionsN0445.reverse.map TopDeduction.fact) ++ initialN0445

theorem traceN0445_checked : topReplay initialN0445 deductionsN0445 = some signsN0445 := by
  decide +kernel

def assumptionsN0446 : List SFact := [Bracket.fact (6,7,9) false]

def initialN0446 : List SFact := assumptionsN0446 ++ signsN0444

def deductionsN0446 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,2,4,7,9⟩ (Bracket.fact (6,4,9) false)),
   .basic (.plucker ⟨6,2,5,7,9⟩ (Bracket.fact (6,5,9) false)),
   .basic (.plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨7,3,4,6,9⟩ (Bracket.fact (7,4,9) false)),
   .basic (.plucker ⟨7,3,5,6,9⟩ (Bracket.fact (7,5,9) false))]

def signsN0446 : List SFact := (deductionsN0446.reverse.map TopDeduction.fact) ++ initialN0446

theorem traceN0446_checked : topReplay initialN0446 deductionsN0446 = some signsN0446 := by
  decide +kernel

def assumptionsN0447 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialN0447 : List SFact := assumptionsN0447 ++ signsN0410

def deductionsN0447 : List TopDeduction := []

def signsN0447 : List SFact := (deductionsN0447.reverse.map TopDeduction.fact) ++ initialN0447

theorem traceN0447_checked : topReplay initialN0447 deductionsN0447 = some signsN0447 := by
  decide +kernel

def assumptionsN0448 : List SFact := [Bracket.fact (6,7,8) true]

def initialN0448 : List SFact := assumptionsN0448 ++ signsN0447

def deductionsN0448 : List TopDeduction := []

def signsN0448 : List SFact := (deductionsN0448.reverse.map TopDeduction.fact) ++ initialN0448

theorem traceN0448_checked : topReplay initialN0448 deductionsN0448 = some signsN0448 := by
  decide +kernel

def assumptionsN0449 : List SFact := [Bracket.fact (6,7,9) true]

def initialN0449 : List SFact := assumptionsN0449 ++ signsN0448

def deductionsN0449 : List TopDeduction := []

def signsN0449 : List SFact := (deductionsN0449.reverse.map TopDeduction.fact) ++ initialN0449

theorem traceN0449_checked : topReplay initialN0449 deductionsN0449 = some signsN0449 := by
  decide +kernel

def assumptionsN0450 : List SFact := [Bracket.fact (6,8,9) true]

def initialN0450 : List SFact := assumptionsN0450 ++ signsN0449

def deductionsN0450 : List TopDeduction :=
  [.basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,4,6) false)),
   .basic (.plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) false)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,4,6,8⟩ (Bracket.fact (9,4,6) false)),
   .basic (.plucker ⟨9,3,4,6,7⟩ (Bracket.fact (9,4,7) false)),
   .basic (.via ⟨4,5,9,8,2,4⟩),
   .basic (.via ⟨3,4,6,7,4,8⟩)]

def signsN0450 : List SFact := (deductionsN0450.reverse.map TopDeduction.fact) ++ initialN0450

theorem traceN0450_checked : topReplay initialN0450 deductionsN0450 = some signsN0450 := by
  decide +kernel

def assumptionsN0451 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0451 : List SFact := assumptionsN0451 ++ signsN0450

def deductionsN0451 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨0,3,8,7,5,0⟩)]

def signsN0451 : List SFact := (deductionsN0451.reverse.map TopDeduction.fact) ++ initialN0451

theorem traceN0451_checked : topReplay initialN0451 deductionsN0451 = some signsN0451 := by
  decide +kernel

def assumptionsN0452 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0452 : List SFact := assumptionsN0452 ++ signsN0450

def deductionsN0452 : List TopDeduction :=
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

def signsN0452 : List SFact := (deductionsN0452.reverse.map TopDeduction.fact) ++ initialN0452

theorem traceN0452_checked : topReplay initialN0452 deductionsN0452 = some signsN0452 := by
  decide +kernel

def assumptionsN0453 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0453 : List SFact := assumptionsN0453 ++ signsN0450

def deductionsN0453 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨8,0,2,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,2,6,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨9,0,2,4,8⟩ (Bracket.fact (9,0,4) true))]

def signsN0453 : List SFact := (deductionsN0453.reverse.map TopDeduction.fact) ++ initialN0453

theorem traceN0453_checked : topReplay initialN0453 deductionsN0453 = some signsN0453 := by
  decide +kernel

def assumptionsN0454 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0454 : List SFact := assumptionsN0454 ++ signsN0450

def deductionsN0454 : List TopDeduction :=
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

def signsN0454 : List SFact := (deductionsN0454.reverse.map TopDeduction.fact) ++ initialN0454

theorem traceN0454_checked : topReplay initialN0454 deductionsN0454 = some signsN0454 := by
  decide +kernel

def assumptionsN0455 : List SFact := [Bracket.fact (6,8,9) false]

def initialN0455 : List SFact := assumptionsN0455 ++ signsN0449

def deductionsN0455 : List TopDeduction :=
  [.basic (.plucker ⟨8,5,1,6,9⟩ (Bracket.fact (8,5,6) true)),
   .basic (.plucker ⟨9,5,1,6,8⟩ (Bracket.fact (9,5,6) true))]

def signsN0455 : List SFact := (deductionsN0455.reverse.map TopDeduction.fact) ++ initialN0455

theorem traceN0455_checked : topReplay initialN0455 deductionsN0455 = some signsN0455 := by
  decide +kernel

def assumptionsN0456 : List SFact := [Bracket.fact (7,8,9) true]

def initialN0456 : List SFact := assumptionsN0456 ++ signsN0455

def deductionsN0456 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,4,7) false)),
   .basic (.plucker ⟨9,3,4,7,8⟩ (Bracket.fact (9,4,7) false))]

def signsN0456 : List SFact := (deductionsN0456.reverse.map TopDeduction.fact) ++ initialN0456

theorem traceN0456_checked : topReplay initialN0456 deductionsN0456 = some signsN0456 := by
  decide +kernel

def assumptionsN0457 : List SFact := [Bracket.fact (7,8,9) false]

def initialN0457 : List SFact := assumptionsN0457 ++ signsN0455

def deductionsN0457 : List TopDeduction :=
  [.basic (.plucker ⟨8,5,1,7,9⟩ (Bracket.fact (8,5,7) true)),
   .basic (.plucker ⟨9,5,1,7,8⟩ (Bracket.fact (9,5,7) true))]

def signsN0457 : List SFact := (deductionsN0457.reverse.map TopDeduction.fact) ++ initialN0457

theorem traceN0457_checked : topReplay initialN0457 deductionsN0457 = some signsN0457 := by
  decide +kernel

def assumptionsN0458 : List SFact := [Bracket.fact (6,7,9) false]

def initialN0458 : List SFact := assumptionsN0458 ++ signsN0448

def deductionsN0458 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,2,4,7,9⟩ (Bracket.fact (6,4,9) false)),
   .basic (.plucker ⟨6,2,5,7,9⟩ (Bracket.fact (6,5,9) false)),
   .basic (.plucker ⟨6,2,7,8,9⟩ (Bracket.fact (6,8,9) false)),
   .basic (.plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨7,3,4,6,9⟩ (Bracket.fact (7,4,9) false)),
   .basic (.plucker ⟨7,3,5,6,9⟩ (Bracket.fact (7,5,9) false)),
   .basic (.plucker ⟨7,3,6,8,9⟩ (Bracket.fact (7,8,9) false)),
   .basic (.plucker ⟨8,5,1,6,9⟩ (Bracket.fact (8,5,6) true)),
   .basic (.plucker ⟨8,5,1,7,9⟩ (Bracket.fact (8,5,7) true)),
   .basic (.plucker ⟨9,3,4,1,6⟩ (Bracket.fact (9,4,1) true))]

def signsN0458 : List SFact := (deductionsN0458.reverse.map TopDeduction.fact) ++ initialN0458

theorem traceN0458_checked : topReplay initialN0458 deductionsN0458 = some signsN0458 := by
  decide +kernel

def assumptionsN0459 : List SFact := [Bracket.fact (6,7,8) false]

def initialN0459 : List SFact := assumptionsN0459 ++ signsN0447

def deductionsN0459 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,0,8) true)),
   .basic (.plucker ⟨6,2,4,7,8⟩ (Bracket.fact (6,4,8) false)),
   .basic (.plucker ⟨6,2,5,7,8⟩ (Bracket.fact (6,5,8) false)),
   .basic (.plucker ⟨7,0,3,6,8⟩ (Bracket.fact (7,0,8) true)),
   .basic (.plucker ⟨7,2,3,6,8⟩ (Bracket.fact (7,2,8) true)),
   .basic (.plucker ⟨7,3,4,6,8⟩ (Bracket.fact (7,4,8) false)),
   .basic (.plucker ⟨7,3,5,6,8⟩ (Bracket.fact (7,5,8) false)),
   .basic (.plucker ⟨8,3,4,1,6⟩ (Bracket.fact (8,4,1) true)),
   .basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,7,9) true)),
   .basic (.plucker ⟨9,5,1,6,8⟩ (Bracket.fact (9,5,6) true)),
   .basic (.plucker ⟨9,5,1,7,8⟩ (Bracket.fact (9,5,7) true)),
   .basic (.via ⟨3,8,6,9,6,0⟩),
   .basic (.via ⟨3,8,7,9,7,0⟩),
   .basic (.via ⟨0,9,1,7,2,9⟩),
   .basic (.via ⟨3,8,1,9,4,1⟩),
   .basic (.via ⟨3,8,6,9,4,6⟩),
   .basic (.via ⟨4,6,8,7,9,4⟩),
   .basic (.via ⟨4,6,8,7,6,9⟩)]

def signsN0459 : List SFact := (deductionsN0459.reverse.map TopDeduction.fact) ++ initialN0459

theorem traceN0459_checked : topReplay initialN0459 deductionsN0459 = some signsN0459 := by
  decide +kernel

def assumptionsN0460 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialN0460 : List SFact := assumptionsN0460 ++ signsN0410

def deductionsN0460 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,5,9⟩ (Bracket.fact (8,3,5) true)),
   .basic (.plucker ⟨9,3,4,5,8⟩ (Bracket.fact (9,3,5) true))]

def signsN0460 : List SFact := (deductionsN0460.reverse.map TopDeduction.fact) ++ initialN0460

theorem traceN0460_checked : topReplay initialN0460 deductionsN0460 = some signsN0460 := by
  decide +kernel

def assumptionsN0461 : List SFact := [Bracket.fact (6,7,8) true]

def initialN0461 : List SFact := assumptionsN0461 ++ signsN0460

def deductionsN0461 : List TopDeduction := []

def signsN0461 : List SFact := (deductionsN0461.reverse.map TopDeduction.fact) ++ initialN0461

theorem traceN0461_checked : topReplay initialN0461 deductionsN0461 = some signsN0461 := by
  decide +kernel

def assumptionsN0462 : List SFact := [Bracket.fact (6,7,9) true]

def initialN0462 : List SFact := assumptionsN0462 ++ signsN0461

def deductionsN0462 : List TopDeduction := []

def signsN0462 : List SFact := (deductionsN0462.reverse.map TopDeduction.fact) ++ initialN0462

theorem traceN0462_checked : topReplay initialN0462 deductionsN0462 = some signsN0462 := by
  decide +kernel

def assumptionsN0463 : List SFact := [Bracket.fact (6,8,9) true]

def initialN0463 : List SFact := assumptionsN0463 ++ signsN0462

def deductionsN0463 : List TopDeduction :=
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

def signsN0463 : List SFact := (deductionsN0463.reverse.map TopDeduction.fact) ++ initialN0463

theorem traceN0463_checked : topReplay initialN0463 deductionsN0463 = some signsN0463 := by
  decide +kernel

def assumptionsN0464 : List SFact := [Bracket.fact (6,8,9) false]

def initialN0464 : List SFact := assumptionsN0464 ++ signsN0462

def deductionsN0464 : List TopDeduction := []

def signsN0464 : List SFact := (deductionsN0464.reverse.map TopDeduction.fact) ++ initialN0464

theorem traceN0464_checked : topReplay initialN0464 deductionsN0464 = some signsN0464 := by
  decide +kernel

def assumptionsN0465 : List SFact := [Bracket.fact (7,8,9) true]

def initialN0465 : List SFact := assumptionsN0465 ++ signsN0464

def deductionsN0465 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,4,7) false)),
   .basic (.plucker ⟨8,3,5,7,9⟩ (Bracket.fact (8,5,7) false)),
   .basic (.plucker ⟨9,3,4,7,8⟩ (Bracket.fact (9,4,7) false)),
   .basic (.plucker ⟨9,3,5,7,8⟩ (Bracket.fact (9,5,7) false))]

def signsN0465 : List SFact := (deductionsN0465.reverse.map TopDeduction.fact) ++ initialN0465

theorem traceN0465_checked : topReplay initialN0465 deductionsN0465 = some signsN0465 := by
  decide +kernel

def assumptionsN0466 : List SFact := [Bracket.fact (7,8,9) false]

def initialN0466 : List SFact := assumptionsN0466 ++ signsN0464

def deductionsN0466 : List TopDeduction := []

def signsN0466 : List SFact := (deductionsN0466.reverse.map TopDeduction.fact) ++ initialN0466

theorem traceN0466_checked : topReplay initialN0466 deductionsN0466 = some signsN0466 := by
  decide +kernel

def assumptionsN0467 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0467 : List SFact := assumptionsN0467 ++ signsN0466

def deductionsN0467 : List TopDeduction :=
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
   .basic (.via ⟨0,3,8,7,4,0⟩),
   .basic (.via ⟨0,3,8,9,4,0⟩),
   .basic (.via ⟨0,3,4,7,5,0⟩),
   .basic (.via ⟨0,3,4,9,5,0⟩)]

def signsN0467 : List SFact := (deductionsN0467.reverse.map TopDeduction.fact) ++ initialN0467

theorem traceN0467_checked : topReplay initialN0467 deductionsN0467 = some signsN0467 := by
  decide +kernel

def assumptionsN0468 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0468 : List SFact := assumptionsN0468 ++ signsN0466

def deductionsN0468 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨8,0,3,5,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,0,3,5,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.via ⟨0,3,8,7,5,0⟩),
   .basic (.via ⟨0,3,8,9,5,0⟩)]

def signsN0468 : List SFact := (deductionsN0468.reverse.map TopDeduction.fact) ++ initialN0468

theorem traceN0468_checked : topReplay initialN0468 deductionsN0468 = some signsN0468 := by
  decide +kernel

def assumptionsN0469 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0469 : List SFact := assumptionsN0469 ++ signsN0466

def deductionsN0469 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨5,2,3,6,8⟩ (Bracket.fact (5,2,8) false)),
   .basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false)),
   .basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) true))]

def signsN0469 : List SFact := (deductionsN0469.reverse.map TopDeduction.fact) ++ initialN0469

theorem traceN0469_checked : topReplay initialN0469 deductionsN0469 = some signsN0469 := by
  decide +kernel

def assumptionsN0470 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0470 : List SFact := assumptionsN0470 ++ signsN0466

def deductionsN0470 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) true))]

def signsN0470 : List SFact := (deductionsN0470.reverse.map TopDeduction.fact) ++ initialN0470

theorem traceN0470_checked : topReplay initialN0470 deductionsN0470 = some signsN0470 := by
  decide +kernel

def assumptionsN0471 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0471 : List SFact := assumptionsN0471 ++ signsN0466

def deductionsN0471 : List TopDeduction :=
  [.basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨8,0,2,4,6⟩ (Bracket.fact (8,0,4) true))]

def signsN0471 : List SFact := (deductionsN0471.reverse.map TopDeduction.fact) ++ initialN0471

theorem traceN0471_checked : topReplay initialN0471 deductionsN0471 = some signsN0471 := by
  decide +kernel

def assumptionsN0472 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0472 : List SFact := assumptionsN0472 ++ signsN0466

def deductionsN0472 : List TopDeduction :=
  [.basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨5,2,3,6,8⟩ (Bracket.fact (5,2,8) false)),
   .basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨8,0,2,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,2,5,6⟩ (Bracket.fact (8,0,5) true))]

def signsN0472 : List SFact := (deductionsN0472.reverse.map TopDeduction.fact) ++ initialN0472

theorem traceN0472_checked : topReplay initialN0472 deductionsN0472 = some signsN0472 := by
  decide +kernel

def assumptionsN0473 : List SFact := [Bracket.fact (6,7,9) false]

def initialN0473 : List SFact := assumptionsN0473 ++ signsN0461

def deductionsN0473 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,2,4,7,9⟩ (Bracket.fact (6,4,9) false)),
   .basic (.plucker ⟨6,2,5,7,9⟩ (Bracket.fact (6,5,9) false)),
   .basic (.plucker ⟨6,2,7,8,9⟩ (Bracket.fact (6,8,9) false)),
   .basic (.plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨7,3,4,6,9⟩ (Bracket.fact (7,4,9) false)),
   .basic (.plucker ⟨7,3,5,6,9⟩ (Bracket.fact (7,5,9) false)),
   .basic (.plucker ⟨7,3,6,8,9⟩ (Bracket.fact (7,8,9) false)),
   .basic (.plucker ⟨9,3,4,1,6⟩ (Bracket.fact (9,4,1) true))]

def signsN0473 : List SFact := (deductionsN0473.reverse.map TopDeduction.fact) ++ initialN0473

theorem traceN0473_checked : topReplay initialN0473 deductionsN0473 = some signsN0473 := by
  decide +kernel

def assumptionsN0474 : List SFact := [Bracket.fact (6,7,8) false]

def initialN0474 : List SFact := assumptionsN0474 ++ signsN0460

def deductionsN0474 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,0,8) true)),
   .basic (.plucker ⟨6,2,4,7,8⟩ (Bracket.fact (6,4,8) false)),
   .basic (.plucker ⟨6,2,5,7,8⟩ (Bracket.fact (6,5,8) false)),
   .basic (.plucker ⟨7,0,3,6,8⟩ (Bracket.fact (7,0,8) true)),
   .basic (.plucker ⟨7,2,3,6,8⟩ (Bracket.fact (7,2,8) true)),
   .basic (.plucker ⟨7,3,4,6,8⟩ (Bracket.fact (7,4,8) false)),
   .basic (.plucker ⟨7,3,5,6,8⟩ (Bracket.fact (7,5,8) false)),
   .basic (.plucker ⟨8,3,4,1,6⟩ (Bracket.fact (8,4,1) true)),
   .basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,7,9) true)),
   .basic (.via ⟨3,8,6,9,6,0⟩),
   .basic (.via ⟨3,8,7,9,7,0⟩),
   .basic (.via ⟨0,9,1,7,2,9⟩),
   .basic (.via ⟨3,8,1,9,4,1⟩),
   .basic (.via ⟨3,8,6,9,4,6⟩),
   .basic (.via ⟨4,6,8,7,9,4⟩),
   .basic (.via ⟨3,4,6,9,5,6⟩),
   .basic (.via ⟨5,6,8,7,9,5⟩),
   .basic (.via ⟨4,6,8,7,6,9⟩)]

def signsN0474 : List SFact := (deductionsN0474.reverse.map TopDeduction.fact) ++ initialN0474

theorem traceN0474_checked : topReplay initialN0474 deductionsN0474 = some signsN0474 := by
  decide +kernel

def assumptionsN0475 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialN0475 : List SFact := assumptionsN0475 ++ signsN0410

def deductionsN0475 : List TopDeduction :=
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

def signsN0475 : List SFact := (deductionsN0475.reverse.map TopDeduction.fact) ++ initialN0475

theorem traceN0475_checked : topReplay initialN0475 deductionsN0475 = some signsN0475 := by
  decide +kernel

def assumptionsN0476 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialN0476 : List SFact := assumptionsN0476 ++ signsN0410

def deductionsN0476 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,1,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,1,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.plucker ⟨8,2,1,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) true))]

def signsN0476 : List SFact := (deductionsN0476.reverse.map TopDeduction.fact) ++ initialN0476

theorem traceN0476_checked : topReplay initialN0476 deductionsN0476 = some signsN0476 := by
  decide +kernel

def assumptionsN0477 : List SFact := [Bracket.fact (6,7,8) true]

def initialN0477 : List SFact := assumptionsN0477 ++ signsN0476

def deductionsN0477 : List TopDeduction := []

def signsN0477 : List SFact := (deductionsN0477.reverse.map TopDeduction.fact) ++ initialN0477

theorem traceN0477_checked : topReplay initialN0477 deductionsN0477 = some signsN0477 := by
  decide +kernel

def assumptionsN0478 : List SFact := [Bracket.fact (6,7,9) true]

def initialN0478 : List SFact := assumptionsN0478 ++ signsN0477

def deductionsN0478 : List TopDeduction := []

def signsN0478 : List SFact := (deductionsN0478.reverse.map TopDeduction.fact) ++ initialN0478

theorem traceN0478_checked : topReplay initialN0478 deductionsN0478 = some signsN0478 := by
  decide +kernel

def assumptionsN0479 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0479 : List SFact := assumptionsN0479 ++ signsN0478

def deductionsN0479 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨0,3,8,7,4,0⟩),
   .basic (.via ⟨3,4,6,9,4,0⟩),
   .basic (.via ⟨0,3,4,7,5,0⟩),
   .basic (.via ⟨0,3,4,9,5,0⟩)]

def signsN0479 : List SFact := (deductionsN0479.reverse.map TopDeduction.fact) ++ initialN0479

theorem traceN0479_checked : topReplay initialN0479 deductionsN0479 = some signsN0479 := by
  decide +kernel

def assumptionsN0480 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0480 : List SFact := assumptionsN0480 ++ signsN0478

def deductionsN0480 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨0,3,8,7,5,0⟩),
   .basic (.via ⟨3,4,8,9,5,0⟩)]

def signsN0480 : List SFact := (deductionsN0480.reverse.map TopDeduction.fact) ++ initialN0480

theorem traceN0480_checked : topReplay initialN0480 deductionsN0480 = some signsN0480 := by
  decide +kernel

def assumptionsN0481 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0481 : List SFact := assumptionsN0481 ++ signsN0478

def deductionsN0481 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false))]

def signsN0481 : List SFact := (deductionsN0481.reverse.map TopDeduction.fact) ++ initialN0481

theorem traceN0481_checked : topReplay initialN0481 deductionsN0481 = some signsN0481 := by
  decide +kernel

def assumptionsN0482 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0482 : List SFact := assumptionsN0482 ++ signsN0481

def deductionsN0482 : List TopDeduction := []

def signsN0482 : List SFact := (deductionsN0482.reverse.map TopDeduction.fact) ++ initialN0482

theorem traceN0482_checked : topReplay initialN0482 deductionsN0482 = some signsN0482 := by
  decide +kernel

def assumptionsN0483 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0483 : List SFact := assumptionsN0483 ++ signsN0482

def deductionsN0483 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) true)),
   .basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨6,0,2,4,9⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false)),
   .basic (.via ⟨0,3,9,7,4,0⟩),
   .basic (.via ⟨0,3,4,7,5,0⟩)]

def signsN0483 : List SFact := (deductionsN0483.reverse.map TopDeduction.fact) ++ initialN0483

theorem traceN0483_checked : topReplay initialN0483 deductionsN0483 = some signsN0483 := by
  decide +kernel

def assumptionsN0484 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0484 : List SFact := assumptionsN0484 ++ signsN0482

def deductionsN0484 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) true)),
   .basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨9,0,5,1,6⟩ (Bracket.fact (9,0,5) false)),
   .basic (.via ⟨0,3,9,7,5,0⟩)]

def signsN0484 : List SFact := (deductionsN0484.reverse.map TopDeduction.fact) ++ initialN0484

theorem traceN0484_checked : topReplay initialN0484 deductionsN0484 = some signsN0484 := by
  decide +kernel

def assumptionsN0485 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0485 : List SFact := assumptionsN0485 ++ signsN0482

def deductionsN0485 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) true)),
   .basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,2,9) false)),
   .basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) false))]

def signsN0485 : List SFact := (deductionsN0485.reverse.map TopDeduction.fact) ++ initialN0485

theorem traceN0485_checked : topReplay initialN0485 deductionsN0485 = some signsN0485 := by
  decide +kernel

def assumptionsN0486 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0486 : List SFact := assumptionsN0486 ++ signsN0482

def deductionsN0486 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true))]

def signsN0486 : List SFact := (deductionsN0486.reverse.map TopDeduction.fact) ++ initialN0486

theorem traceN0486_checked : topReplay initialN0486 deductionsN0486 = some signsN0486 := by
  decide +kernel

def assumptionsN0487 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0487 : List SFact := assumptionsN0487 ++ signsN0486

def deductionsN0487 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) false)),
   .basic (.plucker ⟨9,2,4,5,1⟩ (Bracket.fact (9,2,5) false))]

def signsN0487 : List SFact := (deductionsN0487.reverse.map TopDeduction.fact) ++ initialN0487

theorem traceN0487_checked : topReplay initialN0487 deductionsN0487 = some signsN0487 := by
  decide +kernel

def assumptionsN0488 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0488 : List SFact := assumptionsN0488 ++ signsN0486

def deductionsN0488 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨9,0,5,1,7⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,5,1,7⟩ (Bracket.fact (9,2,5) false))]

def signsN0488 : List SFact := (deductionsN0488.reverse.map TopDeduction.fact) ++ initialN0488

theorem traceN0488_checked : topReplay initialN0488 deductionsN0488 = some signsN0488 := by
  decide +kernel

def assumptionsN0489 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0489 : List SFact := assumptionsN0489 ++ signsN0486

def deductionsN0489 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,3,9) false))]

def signsN0489 : List SFact := (deductionsN0489.reverse.map TopDeduction.fact) ++ initialN0489

theorem traceN0489_checked : topReplay initialN0489 deductionsN0489 = some signsN0489 := by
  decide +kernel

def assumptionsN0490 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0490 : List SFact := assumptionsN0490 ++ signsN0486

def deductionsN0490 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false))]

def signsN0490 : List SFact := (deductionsN0490.reverse.map TopDeduction.fact) ++ initialN0490

theorem traceN0490_checked : topReplay initialN0490 deductionsN0490 = some signsN0490 := by
  decide +kernel

def assumptionsN0491 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0491 : List SFact := assumptionsN0491 ++ signsN0486

def deductionsN0491 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨9,0,5,1,7⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true))]

def signsN0491 : List SFact := (deductionsN0491.reverse.map TopDeduction.fact) ++ initialN0491

theorem traceN0491_checked : topReplay initialN0491 deductionsN0491 = some signsN0491 := by
  decide +kernel

def assumptionsN0492 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0492 : List SFact := assumptionsN0492 ++ signsN0486

def deductionsN0492 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,7⟩ (Bracket.fact (9,2,5) true))]

def signsN0492 : List SFact := (deductionsN0492.reverse.map TopDeduction.fact) ++ initialN0492

theorem traceN0492_checked : topReplay initialN0492 deductionsN0492 = some signsN0492 := by
  decide +kernel

def assumptionsN0493 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0493 : List SFact := assumptionsN0493 ++ signsN0486

def deductionsN0493 : List TopDeduction := []

def signsN0493 : List SFact := (deductionsN0493.reverse.map TopDeduction.fact) ++ initialN0493

theorem traceN0493_checked : topReplay initialN0493 deductionsN0493 = some signsN0493 := by
  decide +kernel

def assumptionsN0494 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0494 : List SFact := assumptionsN0494 ++ signsN0486

def deductionsN0494 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,7,1,6,0,4⟩),
   .basic (.via ⟨5,1,6,8,0,4⟩)]

def signsN0494 : List SFact := (deductionsN0494.reverse.map TopDeduction.fact) ++ initialN0494

theorem traceN0494_checked : topReplay initialN0494 deductionsN0494 = some signsN0494 := by
  decide +kernel

def assumptionsN0495 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0495 : List SFact := assumptionsN0495 ++ signsN0486

def deductionsN0495 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,0,3,5,7⟩ (Bracket.fact (9,0,5) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,7⟩ (Bracket.fact (9,2,5) true)),
   .basic (.via ⟨0,7,1,6,0,4⟩),
   .basic (.via ⟨5,1,6,8,0,4⟩),
   .basic (.via ⟨0,7,1,6,0,5⟩),
   .basic (.via ⟨5,1,6,8,0,5⟩)]

def signsN0495 : List SFact := (deductionsN0495.reverse.map TopDeduction.fact) ++ initialN0495

theorem traceN0495_checked : topReplay initialN0495 deductionsN0495 = some signsN0495 := by
  decide +kernel

def assumptionsN0496 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0496 : List SFact := assumptionsN0496 ++ signsN0482

def deductionsN0496 : List TopDeduction :=
  [.basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨6,0,2,4,9⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨9,0,2,4,6⟩ (Bracket.fact (9,0,4) true)),
   .basic (.via ⟨5,1,6,8,0,4⟩)]

def signsN0496 : List SFact := (deductionsN0496.reverse.map TopDeduction.fact) ++ initialN0496

theorem traceN0496_checked : topReplay initialN0496 deductionsN0496 = some signsN0496 := by
  decide +kernel

def assumptionsN0497 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0497 : List SFact := assumptionsN0497 ++ signsN0482

def deductionsN0497 : List TopDeduction :=
  [.basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,2,9) false)),
   .basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) false)),
   .basic (.plucker ⟨6,0,2,4,9⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨9,0,2,4,6⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,0,2,5,6⟩ (Bracket.fact (9,0,5) true)),
   .basic (.via ⟨5,1,6,8,0,4⟩),
   .basic (.via ⟨5,1,6,8,0,5⟩)]

def signsN0497 : List SFact := (deductionsN0497.reverse.map TopDeduction.fact) ++ initialN0497

theorem traceN0497_checked : topReplay initialN0497 deductionsN0497 = some signsN0497 := by
  decide +kernel

def assumptionsN0498 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0498 : List SFact := assumptionsN0498 ++ signsN0481

def deductionsN0498 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,5,7,8⟩ (Bracket.fact (2,5,7) true)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false))]

def signsN0498 : List SFact := (deductionsN0498.reverse.map TopDeduction.fact) ++ initialN0498

theorem traceN0498_checked : topReplay initialN0498 deductionsN0498 = some signsN0498 := by
  decide +kernel

def assumptionsN0499 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0499 : List SFact := assumptionsN0499 ++ signsN0478

def deductionsN0499 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,8,9⟩ (Bracket.fact (0,6,9) false)),
   .basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true))]

def signsN0499 : List SFact := (deductionsN0499.reverse.map TopDeduction.fact) ++ initialN0499

theorem traceN0499_checked : topReplay initialN0499 deductionsN0499 = some signsN0499 := by
  decide +kernel

def assumptionsN0500 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0500 : List SFact := assumptionsN0500 ++ signsN0478

def deductionsN0500 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,8,9⟩ (Bracket.fact (0,6,9) false)),
   .basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨8,0,2,4,6⟩ (Bracket.fact (8,0,4) true))]

def signsN0500 : List SFact := (deductionsN0500.reverse.map TopDeduction.fact) ++ initialN0500

theorem traceN0500_checked : topReplay initialN0500 deductionsN0500 = some signsN0500 := by
  decide +kernel

def assumptionsN0501 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0501 : List SFact := assumptionsN0501 ++ signsN0500

def deductionsN0501 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true))]

def signsN0501 : List SFact := (deductionsN0501.reverse.map TopDeduction.fact) ++ initialN0501

theorem traceN0501_checked : topReplay initialN0501 deductionsN0501 = some signsN0501 := by
  decide +kernel

def assumptionsN0502 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0502 : List SFact := assumptionsN0502 ++ signsN0501

def deductionsN0502 : List TopDeduction :=
  [.basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,4,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,4,5,7⟩ (Bracket.fact (8,2,5) false)),
   .basic (.via ⟨3,4,8,9,5,0⟩),
   .basic (.via ⟨3,4,8,9,5,2⟩)]

def signsN0502 : List SFact := (deductionsN0502.reverse.map TopDeduction.fact) ++ initialN0502

theorem traceN0502_checked : topReplay initialN0502 deductionsN0502 = some signsN0502 := by
  decide +kernel

def assumptionsN0503 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0503 : List SFact := assumptionsN0503 ++ signsN0501

def deductionsN0503 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false))]

def signsN0503 : List SFact := (deductionsN0503.reverse.map TopDeduction.fact) ++ initialN0503

theorem traceN0503_checked : topReplay initialN0503 deductionsN0503 = some signsN0503 := by
  decide +kernel

def assumptionsN0504 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0504 : List SFact := assumptionsN0504 ++ signsN0503

def deductionsN0504 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) false)),
   .basic (.plucker ⟨9,2,4,5,1⟩ (Bracket.fact (9,2,5) false))]

def signsN0504 : List SFact := (deductionsN0504.reverse.map TopDeduction.fact) ++ initialN0504

theorem traceN0504_checked : topReplay initialN0504 deductionsN0504 = some signsN0504 := by
  decide +kernel

def assumptionsN0505 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0505 : List SFact := assumptionsN0505 ++ signsN0503

def deductionsN0505 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨9,0,5,1,7⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,5,1,7⟩ (Bracket.fact (9,2,5) false))]

def signsN0505 : List SFact := (deductionsN0505.reverse.map TopDeduction.fact) ++ initialN0505

theorem traceN0505_checked : topReplay initialN0505 deductionsN0505 = some signsN0505 := by
  decide +kernel

def assumptionsN0506 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0506 : List SFact := assumptionsN0506 ++ signsN0503

def deductionsN0506 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,3,9) false))]

def signsN0506 : List SFact := (deductionsN0506.reverse.map TopDeduction.fact) ++ initialN0506

theorem traceN0506_checked : topReplay initialN0506 deductionsN0506 = some signsN0506 := by
  decide +kernel

def assumptionsN0507 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0507 : List SFact := assumptionsN0507 ++ signsN0503

def deductionsN0507 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false))]

def signsN0507 : List SFact := (deductionsN0507.reverse.map TopDeduction.fact) ++ initialN0507

theorem traceN0507_checked : topReplay initialN0507 deductionsN0507 = some signsN0507 := by
  decide +kernel

def assumptionsN0508 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0508 : List SFact := assumptionsN0508 ++ signsN0503

def deductionsN0508 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨9,0,5,1,7⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true))]

def signsN0508 : List SFact := (deductionsN0508.reverse.map TopDeduction.fact) ++ initialN0508

theorem traceN0508_checked : topReplay initialN0508 deductionsN0508 = some signsN0508 := by
  decide +kernel

def assumptionsN0509 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0509 : List SFact := assumptionsN0509 ++ signsN0503

def deductionsN0509 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,7⟩ (Bracket.fact (9,2,5) true)),
   .basic (.via ⟨5,1,7,8,2,5⟩)]

def signsN0509 : List SFact := (deductionsN0509.reverse.map TopDeduction.fact) ++ initialN0509

theorem traceN0509_checked : topReplay initialN0509 deductionsN0509 = some signsN0509 := by
  decide +kernel

def assumptionsN0510 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0510 : List SFact := assumptionsN0510 ++ signsN0503

def deductionsN0510 : List TopDeduction := []

def signsN0510 : List SFact := (deductionsN0510.reverse.map TopDeduction.fact) ++ initialN0510

theorem traceN0510_checked : topReplay initialN0510 deductionsN0510 = some signsN0510 := by
  decide +kernel

def assumptionsN0511 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0511 : List SFact := assumptionsN0511 ++ signsN0503

def deductionsN0511 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true))]

def signsN0511 : List SFact := (deductionsN0511.reverse.map TopDeduction.fact) ++ initialN0511

theorem traceN0511_checked : topReplay initialN0511 deductionsN0511 = some signsN0511 := by
  decide +kernel

def assumptionsN0512 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0512 : List SFact := assumptionsN0512 ++ signsN0503

def deductionsN0512 : List TopDeduction :=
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

def signsN0512 : List SFact := (deductionsN0512.reverse.map TopDeduction.fact) ++ initialN0512

theorem traceN0512_checked : topReplay initialN0512 deductionsN0512 = some signsN0512 := by
  decide +kernel

def assumptionsN0513 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0513 : List SFact := assumptionsN0513 ++ signsN0501

def deductionsN0513 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨8,0,4,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨3,4,8,9,5,0⟩)]

def signsN0513 : List SFact := (deductionsN0513.reverse.map TopDeduction.fact) ++ initialN0513

theorem traceN0513_checked : topReplay initialN0513 deductionsN0513 = some signsN0513 := by
  decide +kernel

def assumptionsN0514 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0514 : List SFact := assumptionsN0514 ++ signsN0501

def deductionsN0514 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true))]

def signsN0514 : List SFact := (deductionsN0514.reverse.map TopDeduction.fact) ++ initialN0514

theorem traceN0514_checked : topReplay initialN0514 deductionsN0514 = some signsN0514 := by
  decide +kernel

def assumptionsN0515 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0515 : List SFact := assumptionsN0515 ++ signsN0501

def deductionsN0515 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,7) true)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true))]

def signsN0515 : List SFact := (deductionsN0515.reverse.map TopDeduction.fact) ++ initialN0515

theorem traceN0515_checked : topReplay initialN0515 deductionsN0515 = some signsN0515 := by
  decide +kernel

def assumptionsN0516 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0516 : List SFact := assumptionsN0516 ++ signsN0501

def deductionsN0516 : List TopDeduction :=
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

def signsN0516 : List SFact := (deductionsN0516.reverse.map TopDeduction.fact) ++ initialN0516

theorem traceN0516_checked : topReplay initialN0516 deductionsN0516 = some signsN0516 := by
  decide +kernel

def assumptionsN0517 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0517 : List SFact := assumptionsN0517 ++ signsN0500

def deductionsN0517 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false))]

def signsN0517 : List SFact := (deductionsN0517.reverse.map TopDeduction.fact) ++ initialN0517

theorem traceN0517_checked : topReplay initialN0517 deductionsN0517 = some signsN0517 := by
  decide +kernel

def assumptionsN0518 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0518 : List SFact := assumptionsN0518 ++ signsN0478

def deductionsN0518 : List TopDeduction :=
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

def signsN0518 : List SFact := (deductionsN0518.reverse.map TopDeduction.fact) ++ initialN0518

theorem traceN0518_checked : topReplay initialN0518 deductionsN0518 = some signsN0518 := by
  decide +kernel

def assumptionsN0519 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0519 : List SFact := assumptionsN0519 ++ signsN0518

def deductionsN0519 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true))]

def signsN0519 : List SFact := (deductionsN0519.reverse.map TopDeduction.fact) ++ initialN0519

theorem traceN0519_checked : topReplay initialN0519 deductionsN0519 = some signsN0519 := by
  decide +kernel

def assumptionsN0520 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0520 : List SFact := assumptionsN0520 ++ signsN0519

def deductionsN0520 : List TopDeduction := []

def signsN0520 : List SFact := (deductionsN0520.reverse.map TopDeduction.fact) ++ initialN0520

theorem traceN0520_checked : topReplay initialN0520 deductionsN0520 = some signsN0520 := by
  decide +kernel

def assumptionsN0521 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0521 : List SFact := assumptionsN0521 ++ signsN0520

def deductionsN0521 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) false)),
   .basic (.plucker ⟨9,2,4,5,1⟩ (Bracket.fact (9,2,5) false))]

def signsN0521 : List SFact := (deductionsN0521.reverse.map TopDeduction.fact) ++ initialN0521

theorem traceN0521_checked : topReplay initialN0521 deductionsN0521 = some signsN0521 := by
  decide +kernel

def assumptionsN0522 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0522 : List SFact := assumptionsN0522 ++ signsN0520

def deductionsN0522 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨9,0,5,1,7⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,5,1,7⟩ (Bracket.fact (9,2,5) false))]

def signsN0522 : List SFact := (deductionsN0522.reverse.map TopDeduction.fact) ++ initialN0522

theorem traceN0522_checked : topReplay initialN0522 deductionsN0522 = some signsN0522 := by
  decide +kernel

def assumptionsN0523 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0523 : List SFact := assumptionsN0523 ++ signsN0520

def deductionsN0523 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,3,9) false))]

def signsN0523 : List SFact := (deductionsN0523.reverse.map TopDeduction.fact) ++ initialN0523

theorem traceN0523_checked : topReplay initialN0523 deductionsN0523 = some signsN0523 := by
  decide +kernel

def assumptionsN0524 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0524 : List SFact := assumptionsN0524 ++ signsN0520

def deductionsN0524 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false))]

def signsN0524 : List SFact := (deductionsN0524.reverse.map TopDeduction.fact) ++ initialN0524

theorem traceN0524_checked : topReplay initialN0524 deductionsN0524 = some signsN0524 := by
  decide +kernel

def assumptionsN0525 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0525 : List SFact := assumptionsN0525 ++ signsN0520

def deductionsN0525 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨9,0,5,1,7⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true))]

def signsN0525 : List SFact := (deductionsN0525.reverse.map TopDeduction.fact) ++ initialN0525

theorem traceN0525_checked : topReplay initialN0525 deductionsN0525 = some signsN0525 := by
  decide +kernel

def assumptionsN0526 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0526 : List SFact := assumptionsN0526 ++ signsN0520

def deductionsN0526 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,7⟩ (Bracket.fact (9,2,5) true))]

def signsN0526 : List SFact := (deductionsN0526.reverse.map TopDeduction.fact) ++ initialN0526

theorem traceN0526_checked : topReplay initialN0526 deductionsN0526 = some signsN0526 := by
  decide +kernel

def assumptionsN0527 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0527 : List SFact := assumptionsN0527 ++ signsN0520

def deductionsN0527 : List TopDeduction := []

def signsN0527 : List SFact := (deductionsN0527.reverse.map TopDeduction.fact) ++ initialN0527

theorem traceN0527_checked : topReplay initialN0527 deductionsN0527 = some signsN0527 := by
  decide +kernel

def assumptionsN0528 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0528 : List SFact := assumptionsN0528 ++ signsN0520

def deductionsN0528 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true))]

def signsN0528 : List SFact := (deductionsN0528.reverse.map TopDeduction.fact) ++ initialN0528

theorem traceN0528_checked : topReplay initialN0528 deductionsN0528 = some signsN0528 := by
  decide +kernel

def assumptionsN0529 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0529 : List SFact := assumptionsN0529 ++ signsN0520

def deductionsN0529 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,7,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,0,3,5,7⟩ (Bracket.fact (9,0,5) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,7⟩ (Bracket.fact (9,2,5) true))]

def signsN0529 : List SFact := (deductionsN0529.reverse.map TopDeduction.fact) ++ initialN0529

theorem traceN0529_checked : topReplay initialN0529 deductionsN0529 = some signsN0529 := by
  decide +kernel

def assumptionsN0530 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0530 : List SFact := assumptionsN0530 ++ signsN0519

def deductionsN0530 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,5,7,8⟩ (Bracket.fact (2,5,7) true)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false))]

def signsN0530 : List SFact := (deductionsN0530.reverse.map TopDeduction.fact) ++ initialN0530

theorem traceN0530_checked : topReplay initialN0530 deductionsN0530 = some signsN0530 := by
  decide +kernel

def assumptionsN0531 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0531 : List SFact := assumptionsN0531 ++ signsN0519

def deductionsN0531 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,7) true)),
   .basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) true)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨2,0,5,7,8⟩ (Bracket.fact (2,5,7) true)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false))]

def signsN0531 : List SFact := (deductionsN0531.reverse.map TopDeduction.fact) ++ initialN0531

theorem traceN0531_checked : topReplay initialN0531 deductionsN0531 = some signsN0531 := by
  decide +kernel

def assumptionsN0532 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0532 : List SFact := assumptionsN0532 ++ signsN0518

def deductionsN0532 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false))]

def signsN0532 : List SFact := (deductionsN0532.reverse.map TopDeduction.fact) ++ initialN0532

theorem traceN0532_checked : topReplay initialN0532 deductionsN0532 = some signsN0532 := by
  decide +kernel

def assumptionsN0533 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0533 : List SFact := assumptionsN0533 ++ signsN0518

def deductionsN0533 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨5,0,4,6,9⟩ (Bracket.fact (5,0,9) false)),
   .basic (.plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,2,9) false)),
   .basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) false))]

def signsN0533 : List SFact := (deductionsN0533.reverse.map TopDeduction.fact) ++ initialN0533

theorem traceN0533_checked : topReplay initialN0533 deductionsN0533 = some signsN0533 := by
  decide +kernel

def assumptionsN0534 : List SFact := [Bracket.fact (6,7,9) false]

def initialN0534 : List SFact := assumptionsN0534 ++ signsN0477

def deductionsN0534 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,2,4,7,9⟩ (Bracket.fact (6,4,9) false)),
   .basic (.plucker ⟨6,2,5,7,9⟩ (Bracket.fact (6,5,9) false)),
   .basic (.plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨7,3,4,6,9⟩ (Bracket.fact (7,4,9) false)),
   .basic (.plucker ⟨7,3,5,6,9⟩ (Bracket.fact (7,5,9) false)),
   .basic (.plucker ⟨9,3,4,1,6⟩ (Bracket.fact (9,4,1) true))]

def signsN0534 : List SFact := (deductionsN0534.reverse.map TopDeduction.fact) ++ initialN0534

theorem traceN0534_checked : topReplay initialN0534 deductionsN0534 = some signsN0534 := by
  decide +kernel

def assumptionsN0535 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0535 : List SFact := assumptionsN0535 ++ signsN0534

def deductionsN0535 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨0,3,8,7,4,0⟩),
   .basic (.via ⟨3,4,6,9,4,0⟩),
   .basic (.via ⟨0,3,4,7,5,0⟩),
   .basic (.via ⟨0,3,4,9,5,0⟩)]

def signsN0535 : List SFact := (deductionsN0535.reverse.map TopDeduction.fact) ++ initialN0535

theorem traceN0535_checked : topReplay initialN0535 deductionsN0535 = some signsN0535 := by
  decide +kernel

def assumptionsN0536 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0536 : List SFact := assumptionsN0536 ++ signsN0534

def deductionsN0536 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨0,3,8,7,5,0⟩),
   .basic (.via ⟨3,4,6,9,5,0⟩)]

def signsN0536 : List SFact := (deductionsN0536.reverse.map TopDeduction.fact) ++ initialN0536

theorem traceN0536_checked : topReplay initialN0536 deductionsN0536 = some signsN0536 := by
  decide +kernel

def assumptionsN0537 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0537 : List SFact := assumptionsN0537 ++ signsN0534

def deductionsN0537 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false))]

def signsN0537 : List SFact := (deductionsN0537.reverse.map TopDeduction.fact) ++ initialN0537

theorem traceN0537_checked : topReplay initialN0537 deductionsN0537 = some signsN0537 := by
  decide +kernel

def assumptionsN0538 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0538 : List SFact := assumptionsN0538 ++ signsN0534

def deductionsN0538 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true))]

def signsN0538 : List SFact := (deductionsN0538.reverse.map TopDeduction.fact) ++ initialN0538

theorem traceN0538_checked : topReplay initialN0538 deductionsN0538 = some signsN0538 := by
  decide +kernel

def assumptionsN0539 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0539 : List SFact := assumptionsN0539 ++ signsN0534

def deductionsN0539 : List TopDeduction :=
  [.basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨8,0,2,4,6⟩ (Bracket.fact (8,0,4) true))]

def signsN0539 : List SFact := (deductionsN0539.reverse.map TopDeduction.fact) ++ initialN0539

theorem traceN0539_checked : topReplay initialN0539 deductionsN0539 = some signsN0539 := by
  decide +kernel

def assumptionsN0540 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0540 : List SFact := assumptionsN0540 ++ signsN0534

def deductionsN0540 : List TopDeduction :=
  [.basic (.plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false)),
   .basic (.plucker ⟨6,0,2,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨8,0,2,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,2,5,6⟩ (Bracket.fact (8,0,5) true))]

def signsN0540 : List SFact := (deductionsN0540.reverse.map TopDeduction.fact) ++ initialN0540

theorem traceN0540_checked : topReplay initialN0540 deductionsN0540 = some signsN0540 := by
  decide +kernel

def assumptionsN0541 : List SFact := [Bracket.fact (6,7,8) false]

def initialN0541 : List SFact := assumptionsN0541 ++ signsN0476

def deductionsN0541 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,0,8) true)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,0,7,8,9⟩ (Bracket.fact (6,7,9) false)),
   .basic (.plucker ⟨6,2,4,7,8⟩ (Bracket.fact (6,4,8) false)),
   .basic (.plucker ⟨6,2,4,7,9⟩ (Bracket.fact (6,4,9) false)),
   .basic (.plucker ⟨6,2,5,7,8⟩ (Bracket.fact (6,5,8) false)),
   .basic (.plucker ⟨6,2,5,7,9⟩ (Bracket.fact (6,5,9) false)),
   .basic (.plucker ⟨7,0,3,6,8⟩ (Bracket.fact (7,0,8) true)),
   .basic (.plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,6,8⟩ (Bracket.fact (7,2,8) true)),
   .basic (.plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨7,3,4,6,8⟩ (Bracket.fact (7,4,8) false)),
   .basic (.plucker ⟨7,3,4,6,9⟩ (Bracket.fact (7,4,9) false)),
   .basic (.plucker ⟨7,3,5,6,8⟩ (Bracket.fact (7,5,8) false)),
   .basic (.plucker ⟨7,3,5,6,9⟩ (Bracket.fact (7,5,9) false)),
   .basic (.plucker ⟨8,3,4,1,6⟩ (Bracket.fact (8,4,1) true)),
   .basic (.plucker ⟨9,3,4,1,6⟩ (Bracket.fact (9,4,1) true))]

def signsN0541 : List SFact := (deductionsN0541.reverse.map TopDeduction.fact) ++ initialN0541

theorem traceN0541_checked : topReplay initialN0541 deductionsN0541 = some signsN0541 := by
  decide +kernel

def assumptionsN0542 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialN0542 : List SFact := assumptionsN0542 ++ signsN0410

def deductionsN0542 : List TopDeduction :=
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
   .basic (.via ⟨1,0,3,7,4,8⟩),
   .basic (.via ⟨3,4,6,7,8,6⟩),
   .basic (.via ⟨3,4,6,7,9,6⟩)]

def signsN0542 : List SFact := (deductionsN0542.reverse.map TopDeduction.fact) ++ initialN0542

theorem traceN0542_checked : topReplay initialN0542 deductionsN0542 = some signsN0542 := by
  decide +kernel

end Heilbronn.Ten.SixBoundary.ExactHull
