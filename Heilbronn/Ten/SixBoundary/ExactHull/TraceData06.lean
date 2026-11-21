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

def assumptionsN0377 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) true]

def initialN0377 : List SFact := assumptionsN0377 ++ startingSigns true

def deductionsN0377 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,1,6⟩ (Bracket.fact (2,4,6) true)),
   .basic (.plucker ⟨2,0,5,1,6⟩ (Bracket.fact (2,5,6) true)),
   .basic (.plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false)),
   .basic (.plucker ⟨3,0,2,1,9⟩ (Bracket.fact (3,0,9) false)),
   .basic (.plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true)),
   .basic (.plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true)),
   .basic (.plucker ⟨4,2,3,6,7⟩ (Bracket.fact (4,2,7) false)),
   .basic (.plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true)),
   .basic (.plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true)),
   .basic (.plucker ⟨1,0,2,4,6⟩ (Bracket.fact (1,4,6) false)),
   .basic (.plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false)),
   .basic (.plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,2,3,1,8⟩ (Bracket.fact (6,2,8) true)),
   .basic (.plucker ⟨6,2,3,1,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,0,4) true))]

def signsN0377 : List SFact := (deductionsN0377.reverse.map TopDeduction.fact) ++ initialN0377

theorem traceN0377_checked : topReplay initialN0377 deductionsN0377 = some signsN0377 := by
  decide +kernel

def assumptionsN0378 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialN0378 : List SFact := assumptionsN0378 ++ signsN0377

def deductionsN0378 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,1,9⟩ (Bracket.fact (8,4,1) true)),
   .basic (.plucker ⟨9,3,4,1,8⟩ (Bracket.fact (9,4,1) true))]

def signsN0378 : List SFact := (deductionsN0378.reverse.map TopDeduction.fact) ++ initialN0378

theorem traceN0378_checked : topReplay initialN0378 deductionsN0378 = some signsN0378 := by
  decide +kernel

def assumptionsN0379 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialN0379 : List SFact := assumptionsN0379 ++ signsN0377

def deductionsN0379 : List TopDeduction := []

def signsN0379 : List SFact := (deductionsN0379.reverse.map TopDeduction.fact) ++ initialN0379

theorem traceN0379_checked : topReplay initialN0379 deductionsN0379 = some signsN0379 := by
  decide +kernel

def assumptionsN0380 : List SFact := [Bracket.fact (6,7,8) true]

def initialN0380 : List SFact := assumptionsN0380 ++ signsN0379

def deductionsN0380 : List TopDeduction :=
  [.basic (.plucker ⟨6,2,4,7,8⟩ (Bracket.fact (6,4,8) true)),
   .basic (.plucker ⟨7,3,4,6,8⟩ (Bracket.fact (7,4,8) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨4,0,2,6,8⟩ (Bracket.fact (4,0,8) false))]

def signsN0380 : List SFact := (deductionsN0380.reverse.map TopDeduction.fact) ++ initialN0380

theorem traceN0380_checked : topReplay initialN0380 deductionsN0380 = some signsN0380 := by
  decide +kernel

def assumptionsN0381 : List SFact := [Bracket.fact (6,7,9) true]

def initialN0381 : List SFact := assumptionsN0381 ++ signsN0380

def deductionsN0381 : List TopDeduction :=
  [.basic (.plucker ⟨6,2,4,7,9⟩ (Bracket.fact (6,4,9) true)),
   .basic (.plucker ⟨7,3,4,6,9⟩ (Bracket.fact (7,4,9) true)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨4,0,2,6,9⟩ (Bracket.fact (4,0,9) false))]

def signsN0381 : List SFact := (deductionsN0381.reverse.map TopDeduction.fact) ++ initialN0381

theorem traceN0381_checked : topReplay initialN0381 deductionsN0381 = some signsN0381 := by
  decide +kernel

def assumptionsN0382 : List SFact := [Bracket.fact (6,8,9) true]

def initialN0382 : List SFact := assumptionsN0382 ++ signsN0381

def deductionsN0382 : List TopDeduction :=
  [.basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) false))]

def signsN0382 : List SFact := (deductionsN0382.reverse.map TopDeduction.fact) ++ initialN0382

theorem traceN0382_checked : topReplay initialN0382 deductionsN0382 = some signsN0382 := by
  decide +kernel

def assumptionsN0383 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0383 : List SFact := assumptionsN0383 ++ signsN0382

def deductionsN0383 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨8,0,4,5,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨0,3,8,7,5,0⟩)]

def signsN0383 : List SFact := (deductionsN0383.reverse.map TopDeduction.fact) ++ initialN0383

theorem traceN0383_checked : topReplay initialN0383 deductionsN0383 = some signsN0383 := by
  decide +kernel

def assumptionsN0384 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0384 : List SFact := assumptionsN0384 ++ signsN0382

def deductionsN0384 : List TopDeduction :=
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

def signsN0384 : List SFact := (deductionsN0384.reverse.map TopDeduction.fact) ++ initialN0384

theorem traceN0384_checked : topReplay initialN0384 deductionsN0384 = some signsN0384 := by
  decide +kernel

def assumptionsN0385 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0385 : List SFact := assumptionsN0385 ++ signsN0382

def deductionsN0385 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,2,6,9⟩ (Bracket.fact (8,0,9) false))]

def signsN0385 : List SFact := (deductionsN0385.reverse.map TopDeduction.fact) ++ initialN0385

theorem traceN0385_checked : topReplay initialN0385 deductionsN0385 = some signsN0385 := by
  decide +kernel

def assumptionsN0386 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0386 : List SFact := assumptionsN0386 ++ signsN0382

def deductionsN0386 : List TopDeduction :=
  [.basic (.plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) false)),
   .basic (.plucker ⟨5,2,4,8,9⟩ (Bracket.fact (5,2,9) false)),
   .basic (.plucker ⟨5,2,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false)),
   .basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) false)),
   .basic (.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨8,0,2,5,6⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.via ⟨0,8,1,9,0,5⟩)]

def signsN0386 : List SFact := (deductionsN0386.reverse.map TopDeduction.fact) ++ initialN0386

theorem traceN0386_checked : topReplay initialN0386 deductionsN0386 = some signsN0386 := by
  decide +kernel

def assumptionsN0387 : List SFact := [Bracket.fact (6,8,9) false]

def initialN0387 : List SFact := assumptionsN0387 ++ signsN0381

def deductionsN0387 : List TopDeduction :=
  [.basic (.plucker ⟨8,4,5,6,9⟩ (Bracket.fact (8,5,6) true)),
   .basic (.plucker ⟨9,4,5,6,8⟩ (Bracket.fact (9,5,6) true))]

def signsN0387 : List SFact := (deductionsN0387.reverse.map TopDeduction.fact) ++ initialN0387

theorem traceN0387_checked : topReplay initialN0387 deductionsN0387 = some signsN0387 := by
  decide +kernel

def assumptionsN0388 : List SFact := [Bracket.fact (6,7,9) false]

def initialN0388 : List SFact := assumptionsN0388 ++ signsN0380

def deductionsN0388 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,2,5,7,9⟩ (Bracket.fact (6,5,9) false)),
   .basic (.plucker ⟨6,2,7,8,9⟩ (Bracket.fact (6,8,9) false)),
   .basic (.plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨7,3,5,6,9⟩ (Bracket.fact (7,5,9) false)),
   .basic (.plucker ⟨7,3,6,8,9⟩ (Bracket.fact (7,8,9) false)),
   .basic (.plucker ⟨8,4,5,6,9⟩ (Bracket.fact (8,5,6) true)),
   .basic (.plucker ⟨8,4,5,7,9⟩ (Bracket.fact (8,5,7) true))]

def signsN0388 : List SFact := (deductionsN0388.reverse.map TopDeduction.fact) ++ initialN0388

theorem traceN0388_checked : topReplay initialN0388 deductionsN0388 = some signsN0388 := by
  decide +kernel

def assumptionsN0389 : List SFact := [Bracket.fact (6,7,8) false]

def initialN0389 : List SFact := assumptionsN0389 ++ signsN0379

def deductionsN0389 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,0,8) true)),
   .basic (.plucker ⟨6,2,5,7,8⟩ (Bracket.fact (6,5,8) false)),
   .basic (.plucker ⟨7,0,3,6,8⟩ (Bracket.fact (7,0,8) true)),
   .basic (.plucker ⟨7,2,3,6,8⟩ (Bracket.fact (7,2,8) true)),
   .basic (.plucker ⟨7,3,5,6,8⟩ (Bracket.fact (7,5,8) false))]

def signsN0389 : List SFact := (deductionsN0389.reverse.map TopDeduction.fact) ++ initialN0389

theorem traceN0389_checked : topReplay initialN0389 deductionsN0389 = some signsN0389 := by
  decide +kernel

def assumptionsN0390 : List SFact := [Bracket.fact (6,7,9) true]

def initialN0390 : List SFact := assumptionsN0390 ++ signsN0389

def deductionsN0390 : List TopDeduction :=
  [.basic (.plucker ⟨6,2,4,7,9⟩ (Bracket.fact (6,4,9) true)),
   .basic (.plucker ⟨6,2,7,8,9⟩ (Bracket.fact (6,8,9) true)),
   .basic (.plucker ⟨7,3,4,6,9⟩ (Bracket.fact (7,4,9) true)),
   .basic (.plucker ⟨7,3,6,8,9⟩ (Bracket.fact (7,8,9) true)),
   .basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,4,6) false)),
   .basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,4,7) false)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .cut ⟨0,4,3,8,6,true⟩,
   .basic (.via ⟨4,5,6,8,2,4⟩)]

def signsN0390 : List SFact := (deductionsN0390.reverse.map TopDeduction.fact) ++ initialN0390

theorem traceN0390_checked : topReplay initialN0390 deductionsN0390 = some signsN0390 := by
  decide +kernel

def assumptionsN0391 : List SFact := [Bracket.fact (6,7,9) false]

def initialN0391 : List SFact := assumptionsN0391 ++ signsN0389

def deductionsN0391 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,2,5,7,9⟩ (Bracket.fact (6,5,9) false)),
   .basic (.plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨7,3,5,6,9⟩ (Bracket.fact (7,5,9) false))]

def signsN0391 : List SFact := (deductionsN0391.reverse.map TopDeduction.fact) ++ initialN0391

theorem traceN0391_checked : topReplay initialN0391 deductionsN0391 = some signsN0391 := by
  decide +kernel

def assumptionsN0392 : List SFact := [Bracket.fact (6,8,9) true]

def initialN0392 : List SFact := assumptionsN0392 ++ signsN0391

def deductionsN0392 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,4,6) false)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,0,4,6,8⟩ (Bracket.fact (9,4,6) false)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .cut ⟨0,4,3,8,6,true⟩,
   .basic (.via ⟨4,5,6,8,2,4⟩)]

def signsN0392 : List SFact := (deductionsN0392.reverse.map TopDeduction.fact) ++ initialN0392

theorem traceN0392_checked : topReplay initialN0392 deductionsN0392 = some signsN0392 := by
  decide +kernel

def assumptionsN0393 : List SFact := [Bracket.fact (6,8,9) false]

def initialN0393 : List SFact := assumptionsN0393 ++ signsN0391

def deductionsN0393 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) true))]

def signsN0393 : List SFact := (deductionsN0393.reverse.map TopDeduction.fact) ++ initialN0393

theorem traceN0393_checked : topReplay initialN0393 deductionsN0393 = some signsN0393 := by
  decide +kernel

def assumptionsN0394 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialN0394 : List SFact := assumptionsN0394 ++ signsN0377

def deductionsN0394 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,5,9⟩ (Bracket.fact (8,3,5) true)),
   .basic (.plucker ⟨9,3,4,5,8⟩ (Bracket.fact (9,3,5) true))]

def signsN0394 : List SFact := (deductionsN0394.reverse.map TopDeduction.fact) ++ initialN0394

theorem traceN0394_checked : topReplay initialN0394 deductionsN0394 = some signsN0394 := by
  decide +kernel

def assumptionsN0395 : List SFact := [Bracket.fact (6,7,8) true]

def initialN0395 : List SFact := assumptionsN0395 ++ signsN0394

def deductionsN0395 : List TopDeduction :=
  [.basic (.plucker ⟨6,2,4,7,8⟩ (Bracket.fact (6,4,8) true)),
   .basic (.plucker ⟨7,3,4,6,8⟩ (Bracket.fact (7,4,8) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨4,0,2,6,8⟩ (Bracket.fact (4,0,8) false))]

def signsN0395 : List SFact := (deductionsN0395.reverse.map TopDeduction.fact) ++ initialN0395

theorem traceN0395_checked : topReplay initialN0395 deductionsN0395 = some signsN0395 := by
  decide +kernel

def assumptionsN0396 : List SFact := [Bracket.fact (6,7,9) true]

def initialN0396 : List SFact := assumptionsN0396 ++ signsN0395

def deductionsN0396 : List TopDeduction :=
  [.basic (.plucker ⟨6,2,4,7,9⟩ (Bracket.fact (6,4,9) true)),
   .basic (.plucker ⟨7,3,4,6,9⟩ (Bracket.fact (7,4,9) true)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨4,0,2,6,9⟩ (Bracket.fact (4,0,9) false))]

def signsN0396 : List SFact := (deductionsN0396.reverse.map TopDeduction.fact) ++ initialN0396

theorem traceN0396_checked : topReplay initialN0396 deductionsN0396 = some signsN0396 := by
  decide +kernel

def assumptionsN0397 : List SFact := [Bracket.fact (6,8,9) true]

def initialN0397 : List SFact := assumptionsN0397 ++ signsN0396

def deductionsN0397 : List TopDeduction :=
  [.basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨8,2,4,5,9⟩ (Bracket.fact (8,2,5) true)),
   .basic (.plucker ⟨8,2,5,6,9⟩ (Bracket.fact (8,5,6) false)),
   .basic (.plucker ⟨8,3,5,6,7⟩ (Bracket.fact (8,5,7) false)),
   .basic (.plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) false)),
   .basic (.plucker ⟨9,2,3,5,8⟩ (Bracket.fact (9,2,5) true)),
   .basic (.plucker ⟨9,2,5,6,8⟩ (Bracket.fact (9,5,6) false)),
   .basic (.plucker ⟨9,3,5,6,7⟩ (Bracket.fact (9,5,7) false))]

def signsN0397 : List SFact := (deductionsN0397.reverse.map TopDeduction.fact) ++ initialN0397

theorem traceN0397_checked : topReplay initialN0397 deductionsN0397 = some signsN0397 := by
  decide +kernel

def assumptionsN0398 : List SFact := [Bracket.fact (6,8,9) false]

def initialN0398 : List SFact := assumptionsN0398 ++ signsN0396

def deductionsN0398 : List TopDeduction := []

def signsN0398 : List SFact := (deductionsN0398.reverse.map TopDeduction.fact) ++ initialN0398

theorem traceN0398_checked : topReplay initialN0398 deductionsN0398 = some signsN0398 := by
  decide +kernel

def assumptionsN0399 : List SFact := [Bracket.fact (7,8,9) true]

def initialN0399 : List SFact := assumptionsN0399 ++ signsN0398

def deductionsN0399 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,5,7,9⟩ (Bracket.fact (8,5,7) false)),
   .basic (.plucker ⟨9,3,5,7,8⟩ (Bracket.fact (9,5,7) false))]

def signsN0399 : List SFact := (deductionsN0399.reverse.map TopDeduction.fact) ++ initialN0399

theorem traceN0399_checked : topReplay initialN0399 deductionsN0399 = some signsN0399 := by
  decide +kernel

def assumptionsN0400 : List SFact := [Bracket.fact (7,8,9) false]

def initialN0400 : List SFact := assumptionsN0400 ++ signsN0398

def deductionsN0400 : List TopDeduction := []

def signsN0400 : List SFact := (deductionsN0400.reverse.map TopDeduction.fact) ++ initialN0400

theorem traceN0400_checked : topReplay initialN0400 deductionsN0400 = some signsN0400 := by
  decide +kernel

def assumptionsN0401 : List SFact := [Bracket.fact (6,7,9) false]

def initialN0401 : List SFact := assumptionsN0401 ++ signsN0395

def deductionsN0401 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,2,5,7,9⟩ (Bracket.fact (6,5,9) false)),
   .basic (.plucker ⟨6,2,7,8,9⟩ (Bracket.fact (6,8,9) false)),
   .basic (.plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨7,3,5,6,9⟩ (Bracket.fact (7,5,9) false)),
   .basic (.plucker ⟨7,3,6,8,9⟩ (Bracket.fact (7,8,9) false))]

def signsN0401 : List SFact := (deductionsN0401.reverse.map TopDeduction.fact) ++ initialN0401

theorem traceN0401_checked : topReplay initialN0401 deductionsN0401 = some signsN0401 := by
  decide +kernel

def assumptionsN0402 : List SFact := [Bracket.fact (6,7,8) false]

def initialN0402 : List SFact := assumptionsN0402 ++ signsN0394

def deductionsN0402 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,0,8) true)),
   .basic (.plucker ⟨6,2,5,7,8⟩ (Bracket.fact (6,5,8) false)),
   .basic (.plucker ⟨7,0,3,6,8⟩ (Bracket.fact (7,0,8) true)),
   .basic (.plucker ⟨7,2,3,6,8⟩ (Bracket.fact (7,2,8) true)),
   .basic (.plucker ⟨7,3,5,6,8⟩ (Bracket.fact (7,5,8) false)),
   .basic (.plucker ⟨8,3,5,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,5,7,9⟩ (Bracket.fact (8,7,9) true)),
   .basic (.via ⟨3,8,6,9,6,0⟩),
   .basic (.via ⟨3,8,7,9,7,0⟩),
   .basic (.via ⟨0,9,1,7,2,9⟩),
   .basic (.via ⟨3,8,6,9,5,6⟩),
   .basic (.via ⟨5,6,8,7,9,5⟩),
   .basic (.via ⟨5,6,8,7,6,9⟩)]

def signsN0402 : List SFact := (deductionsN0402.reverse.map TopDeduction.fact) ++ initialN0402

theorem traceN0402_checked : topReplay initialN0402 deductionsN0402 = some signsN0402 := by
  decide +kernel

def assumptionsN0403 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialN0403 : List SFact := assumptionsN0403 ++ signsN0377

def deductionsN0403 : List TopDeduction :=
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

def signsN0403 : List SFact := (deductionsN0403.reverse.map TopDeduction.fact) ++ initialN0403

theorem traceN0403_checked : topReplay initialN0403 deductionsN0403 = some signsN0403 := by
  decide +kernel

def assumptionsN0404 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialN0404 : List SFact := assumptionsN0404 ++ signsN0377

def deductionsN0404 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,1,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,1,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.plucker ⟨8,2,1,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) true))]

def signsN0404 : List SFact := (deductionsN0404.reverse.map TopDeduction.fact) ++ initialN0404

theorem traceN0404_checked : topReplay initialN0404 deductionsN0404 = some signsN0404 := by
  decide +kernel

def assumptionsN0405 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialN0405 : List SFact := assumptionsN0405 ++ signsN0377

def deductionsN0405 : List TopDeduction :=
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

def signsN0405 : List SFact := (deductionsN0405.reverse.map TopDeduction.fact) ++ initialN0405

theorem traceN0405_checked : topReplay initialN0405 deductionsN0405 = some signsN0405 := by
  decide +kernel

def assumptionsN0406 : List SFact := [Bracket.fact (6,7,8) true]

def initialN0406 : List SFact := assumptionsN0406 ++ signsN0405

def deductionsN0406 : List TopDeduction := []

def signsN0406 : List SFact := (deductionsN0406.reverse.map TopDeduction.fact) ++ initialN0406

theorem traceN0406_checked : topReplay initialN0406 deductionsN0406 = some signsN0406 := by
  decide +kernel

def assumptionsN0407 : List SFact := [Bracket.fact (6,7,9) true]

def initialN0407 : List SFact := assumptionsN0407 ++ signsN0406

def deductionsN0407 : List TopDeduction := []

def signsN0407 : List SFact := (deductionsN0407.reverse.map TopDeduction.fact) ++ initialN0407

theorem traceN0407_checked : topReplay initialN0407 deductionsN0407 = some signsN0407 := by
  decide +kernel

def assumptionsN0408 : List SFact := [Bracket.fact (6,7,9) false]

def initialN0408 : List SFact := assumptionsN0408 ++ signsN0406

def deductionsN0408 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,2,5,7,9⟩ (Bracket.fact (6,5,9) false)),
   .basic (.plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨7,3,5,6,9⟩ (Bracket.fact (7,5,9) false))]

def signsN0408 : List SFact := (deductionsN0408.reverse.map TopDeduction.fact) ++ initialN0408

theorem traceN0408_checked : topReplay initialN0408 deductionsN0408 = some signsN0408 := by
  decide +kernel

def assumptionsN0409 : List SFact := [Bracket.fact (6,7,8) false]

def initialN0409 : List SFact := assumptionsN0409 ++ signsN0405

def deductionsN0409 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,0,8) true)),
   .basic (.plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,0,7,8,9⟩ (Bracket.fact (6,7,9) false)),
   .basic (.plucker ⟨6,2,5,7,8⟩ (Bracket.fact (6,5,8) false)),
   .basic (.plucker ⟨6,2,5,7,9⟩ (Bracket.fact (6,5,9) false)),
   .basic (.plucker ⟨7,0,3,6,8⟩ (Bracket.fact (7,0,8) true)),
   .basic (.plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,6,8⟩ (Bracket.fact (7,2,8) true)),
   .basic (.plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨7,3,5,6,8⟩ (Bracket.fact (7,5,8) false)),
   .basic (.plucker ⟨7,3,5,6,9⟩ (Bracket.fact (7,5,9) false))]

def signsN0409 : List SFact := (deductionsN0409.reverse.map TopDeduction.fact) ++ initialN0409

theorem traceN0409_checked : topReplay initialN0409 deductionsN0409 = some signsN0409 := by
  decide +kernel

end Heilbronn.Ten.SixBoundary.ExactHull
