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

def assumptionsN0293 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialN0293 : List SFact := assumptionsN0293 ++ startingSigns false

def deductionsN0293 : List TopDeduction :=
  [.basic (.plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false)),
   .basic (.plucker ⟨3,0,2,1,9⟩ (Bracket.fact (3,0,9) false)),
   .basic (.plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true)),
   .basic (.plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true)),
   .basic (.plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true)),
   .basic (.plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true)),
   .basic (.plucker ⟨1,0,3,4,6⟩ (Bracket.fact (1,4,6) false)),
   .basic (.plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false))]

def signsN0293 : List SFact := (deductionsN0293.reverse.map TopDeduction.fact) ++ initialN0293

theorem traceN0293_checked : topReplay initialN0293 deductionsN0293 = some signsN0293 := by
  decide +kernel

def assumptionsN0294 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialN0294 : List SFact := assumptionsN0294 ++ signsN0293

def deductionsN0294 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,1,9⟩ (Bracket.fact (8,4,1) true)),
   .basic (.plucker ⟨9,3,4,1,8⟩ (Bracket.fact (9,4,1) true))]

def signsN0294 : List SFact := (deductionsN0294.reverse.map TopDeduction.fact) ++ initialN0294

theorem traceN0294_checked : topReplay initialN0294 deductionsN0294 = some signsN0294 := by
  decide +kernel

def assumptionsN0295 : List SFact := [Bracket.fact (6,7,8) true]

def initialN0295 : List SFact := assumptionsN0295 ++ signsN0294

def deductionsN0295 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,0,8) true)),
   .basic (.plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,2,8) true)),
   .basic (.plucker ⟨6,3,4,7,8⟩ (Bracket.fact (6,4,8) false)),
   .basic (.plucker ⟨6,3,5,7,8⟩ (Bracket.fact (6,5,8) false)),
   .basic (.plucker ⟨7,0,3,6,8⟩ (Bracket.fact (7,0,8) true)),
   .basic (.plucker ⟨7,2,3,6,8⟩ (Bracket.fact (7,2,8) true)),
   .basic (.plucker ⟨7,3,4,6,8⟩ (Bracket.fact (7,4,8) false)),
   .basic (.plucker ⟨7,3,5,6,8⟩ (Bracket.fact (7,5,8) false))]

def signsN0295 : List SFact := (deductionsN0295.reverse.map TopDeduction.fact) ++ initialN0295

theorem traceN0295_checked : topReplay initialN0295 deductionsN0295 = some signsN0295 := by
  decide +kernel

def assumptionsN0296 : List SFact := [Bracket.fact (6,7,9) true]

def initialN0296 : List SFact := assumptionsN0296 ++ signsN0295

def deductionsN0296 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,2,3,7,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨6,3,4,7,9⟩ (Bracket.fact (6,4,9) false)),
   .basic (.plucker ⟨6,3,5,7,9⟩ (Bracket.fact (6,5,9) false)),
   .basic (.plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨7,3,4,6,9⟩ (Bracket.fact (7,4,9) false)),
   .basic (.plucker ⟨7,3,5,6,9⟩ (Bracket.fact (7,5,9) false))]

def signsN0296 : List SFact := (deductionsN0296.reverse.map TopDeduction.fact) ++ initialN0296

theorem traceN0296_checked : topReplay initialN0296 deductionsN0296 = some signsN0296 := by
  decide +kernel

def assumptionsN0297 : List SFact := [Bracket.fact (6,7,9) false]

def initialN0297 : List SFact := assumptionsN0297 ++ signsN0295

def deductionsN0297 : List TopDeduction :=
  [.basic (.plucker ⟨6,3,7,8,9⟩ (Bracket.fact (6,8,9) true)),
   .basic (.plucker ⟨7,3,6,8,9⟩ (Bracket.fact (7,8,9) true)),
   .basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false))]

def signsN0297 : List SFact := (deductionsN0297.reverse.map TopDeduction.fact) ++ initialN0297

theorem traceN0297_checked : topReplay initialN0297 deductionsN0297 = some signsN0297 := by
  decide +kernel

def assumptionsN0298 : List SFact := [Bracket.fact (6,7,8) false]

def initialN0298 : List SFact := assumptionsN0298 ++ signsN0294

def deductionsN0298 : List TopDeduction := []

def signsN0298 : List SFact := (deductionsN0298.reverse.map TopDeduction.fact) ++ initialN0298

theorem traceN0298_checked : topReplay initialN0298 deductionsN0298 = some signsN0298 := by
  decide +kernel

def assumptionsN0299 : List SFact := [Bracket.fact (6,7,9) true]

def initialN0299 : List SFact := assumptionsN0299 ++ signsN0298

def deductionsN0299 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,2,3,7,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨6,3,4,7,9⟩ (Bracket.fact (6,4,9) false)),
   .basic (.plucker ⟨6,3,5,7,9⟩ (Bracket.fact (6,5,9) false)),
   .basic (.plucker ⟨6,3,7,8,9⟩ (Bracket.fact (6,8,9) false)),
   .basic (.plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨7,3,4,6,9⟩ (Bracket.fact (7,4,9) false)),
   .basic (.plucker ⟨7,3,5,6,9⟩ (Bracket.fact (7,5,9) false)),
   .basic (.plucker ⟨7,3,6,8,9⟩ (Bracket.fact (7,8,9) false)),
   .basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,4,6) true)),
   .basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,4,7) true)),
   .basic (.plucker ⟨8,4,5,1,6⟩ (Bracket.fact (8,5,6) true)),
   .basic (.plucker ⟨8,4,5,1,7⟩ (Bracket.fact (8,5,7) true))]

def signsN0299 : List SFact := (deductionsN0299.reverse.map TopDeduction.fact) ++ initialN0299

theorem traceN0299_checked : topReplay initialN0299 deductionsN0299 = some signsN0299 := by
  decide +kernel

def assumptionsN0300 : List SFact := [Bracket.fact (6,7,9) false]

def initialN0300 : List SFact := assumptionsN0300 ++ signsN0298

def deductionsN0300 : List TopDeduction := []

def signsN0300 : List SFact := (deductionsN0300.reverse.map TopDeduction.fact) ++ initialN0300

theorem traceN0300_checked : topReplay initialN0300 deductionsN0300 = some signsN0300 := by
  decide +kernel

def assumptionsN0301 : List SFact := [Bracket.fact (6,8,9) true]

def initialN0301 : List SFact := assumptionsN0301 ++ signsN0300

def deductionsN0301 : List TopDeduction := []

def signsN0301 : List SFact := (deductionsN0301.reverse.map TopDeduction.fact) ++ initialN0301

theorem traceN0301_checked : topReplay initialN0301 deductionsN0301 = some signsN0301 := by
  decide +kernel

def assumptionsN0302 : List SFact := [Bracket.fact (7,8,9) true]

def initialN0302 : List SFact := assumptionsN0302 ++ signsN0301

def deductionsN0302 : List TopDeduction := []

def signsN0302 : List SFact := (deductionsN0302.reverse.map TopDeduction.fact) ++ initialN0302

theorem traceN0302_checked : topReplay initialN0302 deductionsN0302 = some signsN0302 := by
  decide +kernel

def assumptionsN0303 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0303 : List SFact := assumptionsN0303 ++ signsN0302

def deductionsN0303 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) false)),
   .basic (.plucker ⟨8,2,4,5,1⟩ (Bracket.fact (8,2,5) false))]

def signsN0303 : List SFact := (deductionsN0303.reverse.map TopDeduction.fact) ++ initialN0303

theorem traceN0303_checked : topReplay initialN0303 deductionsN0303 = some signsN0303 := by
  decide +kernel

def assumptionsN0304 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0304 : List SFact := assumptionsN0304 ++ signsN0302

def deductionsN0304 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) false)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,5,1,6⟩ (Bracket.fact (8,2,5) false))]

def signsN0304 : List SFact := (deductionsN0304.reverse.map TopDeduction.fact) ++ initialN0304

theorem traceN0304_checked : topReplay initialN0304 deductionsN0304 = some signsN0304 := by
  decide +kernel

def assumptionsN0305 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0305 : List SFact := assumptionsN0305 ++ signsN0302

def deductionsN0305 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) false))]

def signsN0305 : List SFact := (deductionsN0305.reverse.map TopDeduction.fact) ++ initialN0305

theorem traceN0305_checked : topReplay initialN0305 deductionsN0305 = some signsN0305 := by
  decide +kernel

def assumptionsN0306 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0306 : List SFact := assumptionsN0306 ++ signsN0302

def deductionsN0306 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false))]

def signsN0306 : List SFact := (deductionsN0306.reverse.map TopDeduction.fact) ++ initialN0306

theorem traceN0306_checked : topReplay initialN0306 deductionsN0306 = some signsN0306 := by
  decide +kernel

def assumptionsN0307 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0307 : List SFact := assumptionsN0307 ++ signsN0302

def deductionsN0307 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨2,8,1,9,2,4⟩)]

def signsN0307 : List SFact := (deductionsN0307.reverse.map TopDeduction.fact) ++ initialN0307

theorem traceN0307_checked : topReplay initialN0307 deductionsN0307 = some signsN0307 := by
  decide +kernel

def assumptionsN0308 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0308 : List SFact := assumptionsN0308 ++ signsN0302

def deductionsN0308 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨2,8,1,9,2,4⟩),
   .basic (.via ⟨0,6,1,7,2,5⟩),
   .basic (.via ⟨2,8,1,9,2,5⟩)]

def signsN0308 : List SFact := (deductionsN0308.reverse.map TopDeduction.fact) ++ initialN0308

theorem traceN0308_checked : topReplay initialN0308 deductionsN0308 = some signsN0308 := by
  decide +kernel

def assumptionsN0309 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0309 : List SFact := assumptionsN0309 ++ signsN0302

def deductionsN0309 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false))]

def signsN0309 : List SFact := (deductionsN0309.reverse.map TopDeduction.fact) ++ initialN0309

theorem traceN0309_checked : topReplay initialN0309 deductionsN0309 = some signsN0309 := by
  decide +kernel

def assumptionsN0310 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0310 : List SFact := assumptionsN0310 ++ signsN0302

def deductionsN0310 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨0,8,1,9,0,4⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨0,4,1,9,2,4⟩)]

def signsN0310 : List SFact := (deductionsN0310.reverse.map TopDeduction.fact) ++ initialN0310

theorem traceN0310_checked : topReplay initialN0310 deductionsN0310 = some signsN0310 := by
  decide +kernel

def assumptionsN0311 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0311 : List SFact := assumptionsN0311 ++ signsN0302

def deductionsN0311 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,0,3,5,6⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨0,8,1,9,0,4⟩),
   .basic (.via ⟨0,6,1,7,0,5⟩),
   .basic (.via ⟨0,8,1,9,0,5⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨0,4,1,9,2,4⟩),
   .basic (.via ⟨0,5,1,7,2,5⟩),
   .basic (.via ⟨0,5,1,9,2,5⟩)]

def signsN0311 : List SFact := (deductionsN0311.reverse.map TopDeduction.fact) ++ initialN0311

theorem traceN0311_checked : topReplay initialN0311 deductionsN0311 = some signsN0311 := by
  decide +kernel

def assumptionsN0312 : List SFact := [Bracket.fact (7,8,9) false]

def initialN0312 : List SFact := assumptionsN0312 ++ signsN0301

def deductionsN0312 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,4,7) true)),
   .basic (.plucker ⟨8,4,5,1,7⟩ (Bracket.fact (8,5,7) true)),
   .basic (.plucker ⟨9,3,4,7,8⟩ (Bracket.fact (9,4,7) true)),
   .basic (.plucker ⟨9,4,5,1,7⟩ (Bracket.fact (9,5,7) true))]

def signsN0312 : List SFact := (deductionsN0312.reverse.map TopDeduction.fact) ++ initialN0312

theorem traceN0312_checked : topReplay initialN0312 deductionsN0312 = some signsN0312 := by
  decide +kernel

def assumptionsN0313 : List SFact := [Bracket.fact (6,8,9) false]

def initialN0313 : List SFact := assumptionsN0313 ++ signsN0300

def deductionsN0313 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,4,6) true)),
   .basic (.plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) true)),
   .basic (.plucker ⟨8,4,5,1,6⟩ (Bracket.fact (8,5,6) true)),
   .basic (.plucker ⟨8,4,1,6,7⟩ (Bracket.fact (8,4,7) true)),
   .basic (.plucker ⟨8,5,1,6,7⟩ (Bracket.fact (8,5,7) true)),
   .basic (.plucker ⟨9,3,4,6,8⟩ (Bracket.fact (9,4,6) true)),
   .basic (.plucker ⟨9,3,4,7,8⟩ (Bracket.fact (9,4,7) true)),
   .basic (.plucker ⟨9,4,5,1,6⟩ (Bracket.fact (9,5,6) true)),
   .basic (.plucker ⟨9,4,5,1,7⟩ (Bracket.fact (9,5,7) true))]

def signsN0313 : List SFact := (deductionsN0313.reverse.map TopDeduction.fact) ++ initialN0313

theorem traceN0313_checked : topReplay initialN0313 deductionsN0313 = some signsN0313 := by
  decide +kernel

def assumptionsN0314 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialN0314 : List SFact := assumptionsN0314 ++ signsN0293

def deductionsN0314 : List TopDeduction := []

def signsN0314 : List SFact := (deductionsN0314.reverse.map TopDeduction.fact) ++ initialN0314

theorem traceN0314_checked : topReplay initialN0314 deductionsN0314 = some signsN0314 := by
  decide +kernel

def assumptionsN0315 : List SFact := [Bracket.fact (6,7,8) true]

def initialN0315 : List SFact := assumptionsN0315 ++ signsN0314

def deductionsN0315 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,0,8) true)),
   .basic (.plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,2,8) true)),
   .basic (.plucker ⟨6,3,4,7,8⟩ (Bracket.fact (6,4,8) false)),
   .basic (.plucker ⟨6,3,5,7,8⟩ (Bracket.fact (6,5,8) false)),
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
   .basic (.via ⟨0,6,1,7,0,9⟩),
   .basic (.via ⟨0,9,1,6,2,9⟩),
   .basic (.via ⟨0,6,1,7,2,9⟩),
   .basic (.via ⟨3,8,1,9,4,1⟩),
   .basic (.via ⟨3,8,6,9,4,6⟩),
   .basic (.via ⟨3,4,6,9,4,7⟩),
   .basic (.via ⟨4,7,8,6,7,9⟩)]

def signsN0315 : List SFact := (deductionsN0315.reverse.map TopDeduction.fact) ++ initialN0315

theorem traceN0315_checked : topReplay initialN0315 deductionsN0315 = some signsN0315 := by
  decide +kernel

def assumptionsN0316 : List SFact := [Bracket.fact (6,7,8) false]

def initialN0316 : List SFact := assumptionsN0316 ++ signsN0314

def deductionsN0316 : List TopDeduction := []

def signsN0316 : List SFact := (deductionsN0316.reverse.map TopDeduction.fact) ++ initialN0316

theorem traceN0316_checked : topReplay initialN0316 deductionsN0316 = some signsN0316 := by
  decide +kernel

def assumptionsN0317 : List SFact := [Bracket.fact (6,7,9) true]

def initialN0317 : List SFact := assumptionsN0317 ++ signsN0316

def deductionsN0317 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,2,3,7,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨6,3,4,7,9⟩ (Bracket.fact (6,4,9) false)),
   .basic (.plucker ⟨6,3,5,7,9⟩ (Bracket.fact (6,5,9) false)),
   .basic (.plucker ⟨6,3,7,8,9⟩ (Bracket.fact (6,8,9) false)),
   .basic (.plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨7,3,4,6,9⟩ (Bracket.fact (7,4,9) false)),
   .basic (.plucker ⟨7,3,5,6,9⟩ (Bracket.fact (7,5,9) false)),
   .basic (.plucker ⟨7,3,6,8,9⟩ (Bracket.fact (7,8,9) false)),
   .basic (.plucker ⟨8,5,1,6,9⟩ (Bracket.fact (8,5,6) true)),
   .basic (.plucker ⟨8,5,1,7,9⟩ (Bracket.fact (8,5,7) true)),
   .basic (.plucker ⟨9,3,4,1,6⟩ (Bracket.fact (9,4,1) true))]

def signsN0317 : List SFact := (deductionsN0317.reverse.map TopDeduction.fact) ++ initialN0317

theorem traceN0317_checked : topReplay initialN0317 deductionsN0317 = some signsN0317 := by
  decide +kernel

def assumptionsN0318 : List SFact := [Bracket.fact (6,7,9) false]

def initialN0318 : List SFact := assumptionsN0318 ++ signsN0316

def deductionsN0318 : List TopDeduction := []

def signsN0318 : List SFact := (deductionsN0318.reverse.map TopDeduction.fact) ++ initialN0318

theorem traceN0318_checked : topReplay initialN0318 deductionsN0318 = some signsN0318 := by
  decide +kernel

def assumptionsN0319 : List SFact := [Bracket.fact (6,8,9) true]

def initialN0319 : List SFact := assumptionsN0319 ++ signsN0318

def deductionsN0319 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,4,6) false)),
   .basic (.plucker ⟨9,3,4,6,8⟩ (Bracket.fact (9,4,6) false))]

def signsN0319 : List SFact := (deductionsN0319.reverse.map TopDeduction.fact) ++ initialN0319

theorem traceN0319_checked : topReplay initialN0319 deductionsN0319 = some signsN0319 := by
  decide +kernel

def assumptionsN0320 : List SFact := [Bracket.fact (7,8,9) true]

def initialN0320 : List SFact := assumptionsN0320 ++ signsN0319

def deductionsN0320 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,4,7) false)),
   .basic (.plucker ⟨9,3,4,7,8⟩ (Bracket.fact (9,4,7) false))]

def signsN0320 : List SFact := (deductionsN0320.reverse.map TopDeduction.fact) ++ initialN0320

theorem traceN0320_checked : topReplay initialN0320 deductionsN0320 = some signsN0320 := by
  decide +kernel

def assumptionsN0321 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0321 : List SFact := assumptionsN0321 ++ signsN0320

def deductionsN0321 : List TopDeduction :=
  [.basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) false)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,5,1,6⟩ (Bracket.fact (8,2,5) false))]

def signsN0321 : List SFact := (deductionsN0321.reverse.map TopDeduction.fact) ++ initialN0321

theorem traceN0321_checked : topReplay initialN0321 deductionsN0321 = some signsN0321 := by
  decide +kernel

def assumptionsN0322 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0322 : List SFact := assumptionsN0322 ++ signsN0321

def deductionsN0322 : List TopDeduction :=
  [.basic (.plucker ⟨5,0,4,6,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,2,9) true)),
   .basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true))]

def signsN0322 : List SFact := (deductionsN0322.reverse.map TopDeduction.fact) ++ initialN0322

theorem traceN0322_checked : topReplay initialN0322 deductionsN0322 = some signsN0322 := by
  decide +kernel

def assumptionsN0323 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0323 : List SFact := assumptionsN0323 ++ signsN0321

def deductionsN0323 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false))]

def signsN0323 : List SFact := (deductionsN0323.reverse.map TopDeduction.fact) ++ initialN0323

theorem traceN0323_checked : topReplay initialN0323 deductionsN0323 = some signsN0323 := by
  decide +kernel

def assumptionsN0324 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0324 : List SFact := assumptionsN0324 ++ signsN0323

def deductionsN0324 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨2,0,5,7,8⟩ (Bracket.fact (2,5,7) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) false))]

def signsN0324 : List SFact := (deductionsN0324.reverse.map TopDeduction.fact) ++ initialN0324

theorem traceN0324_checked : topReplay initialN0324 deductionsN0324 = some signsN0324 := by
  decide +kernel

def assumptionsN0325 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0325 : List SFact := assumptionsN0325 ++ signsN0323

def deductionsN0325 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true))]

def signsN0325 : List SFact := (deductionsN0325.reverse.map TopDeduction.fact) ++ initialN0325

theorem traceN0325_checked : topReplay initialN0325 deductionsN0325 = some signsN0325 := by
  decide +kernel

def assumptionsN0326 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0326 : List SFact := assumptionsN0326 ++ signsN0323

def deductionsN0326 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true))]

def signsN0326 : List SFact := (deductionsN0326.reverse.map TopDeduction.fact) ++ initialN0326

theorem traceN0326_checked : topReplay initialN0326 deductionsN0326 = some signsN0326 := by
  decide +kernel

def assumptionsN0327 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0327 : List SFact := assumptionsN0327 ++ signsN0320

def deductionsN0327 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) false))]

def signsN0327 : List SFact := (deductionsN0327.reverse.map TopDeduction.fact) ++ initialN0327

theorem traceN0327_checked : topReplay initialN0327 deductionsN0327 = some signsN0327 := by
  decide +kernel

def assumptionsN0328 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0328 : List SFact := assumptionsN0328 ++ signsN0320

def deductionsN0328 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true))]

def signsN0328 : List SFact := (deductionsN0328.reverse.map TopDeduction.fact) ++ initialN0328

theorem traceN0328_checked : topReplay initialN0328 deductionsN0328 = some signsN0328 := by
  decide +kernel

def assumptionsN0329 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0329 : List SFact := assumptionsN0329 ++ signsN0320

def deductionsN0329 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.plucker ⟨8,2,3,5,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,2,5⟩),
   .basic (.via ⟨2,8,1,9,2,5⟩)]

def signsN0329 : List SFact := (deductionsN0329.reverse.map TopDeduction.fact) ++ initialN0329

theorem traceN0329_checked : topReplay initialN0329 deductionsN0329 = some signsN0329 := by
  decide +kernel

def assumptionsN0330 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0330 : List SFact := assumptionsN0330 ++ signsN0320

def deductionsN0330 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true))]

def signsN0330 : List SFact := (deductionsN0330.reverse.map TopDeduction.fact) ++ initialN0330

theorem traceN0330_checked : topReplay initialN0330 deductionsN0330 = some signsN0330 := by
  decide +kernel

def assumptionsN0331 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0331 : List SFact := assumptionsN0331 ++ signsN0320

def deductionsN0331 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,5,6⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,0,3,5,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.plucker ⟨8,2,3,5,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,0,5⟩),
   .basic (.via ⟨0,8,1,9,0,5⟩),
   .basic (.via ⟨0,5,1,7,2,5⟩),
   .basic (.via ⟨0,5,1,9,2,5⟩)]

def signsN0331 : List SFact := (deductionsN0331.reverse.map TopDeduction.fact) ++ initialN0331

theorem traceN0331_checked : topReplay initialN0331 deductionsN0331 = some signsN0331 := by
  decide +kernel

def assumptionsN0332 : List SFact := [Bracket.fact (7,8,9) false]

def initialN0332 : List SFact := assumptionsN0332 ++ signsN0319

def deductionsN0332 : List TopDeduction :=
  [.basic (.plucker ⟨8,5,1,7,9⟩ (Bracket.fact (8,5,7) true)),
   .basic (.plucker ⟨9,5,1,7,8⟩ (Bracket.fact (9,5,7) true))]

def signsN0332 : List SFact := (deductionsN0332.reverse.map TopDeduction.fact) ++ initialN0332

theorem traceN0332_checked : topReplay initialN0332 deductionsN0332 = some signsN0332 := by
  decide +kernel

def assumptionsN0333 : List SFact := [Bracket.fact (6,8,9) false]

def initialN0333 : List SFact := assumptionsN0333 ++ signsN0318

def deductionsN0333 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) true)),
   .basic (.plucker ⟨8,5,1,6,9⟩ (Bracket.fact (8,5,6) true)),
   .basic (.plucker ⟨8,5,1,7,9⟩ (Bracket.fact (8,5,7) true)),
   .basic (.plucker ⟨9,5,1,6,8⟩ (Bracket.fact (9,5,6) true)),
   .basic (.plucker ⟨9,5,1,7,8⟩ (Bracket.fact (9,5,7) true))]

def signsN0333 : List SFact := (deductionsN0333.reverse.map TopDeduction.fact) ++ initialN0333

theorem traceN0333_checked : topReplay initialN0333 deductionsN0333 = some signsN0333 := by
  decide +kernel

def assumptionsN0334 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialN0334 : List SFact := assumptionsN0334 ++ signsN0293

def deductionsN0334 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,5,9⟩ (Bracket.fact (8,3,5) true)),
   .basic (.plucker ⟨9,3,4,5,8⟩ (Bracket.fact (9,3,5) true))]

def signsN0334 : List SFact := (deductionsN0334.reverse.map TopDeduction.fact) ++ initialN0334

theorem traceN0334_checked : topReplay initialN0334 deductionsN0334 = some signsN0334 := by
  decide +kernel

def assumptionsN0335 : List SFact := [Bracket.fact (6,7,8) true]

def initialN0335 : List SFact := assumptionsN0335 ++ signsN0334

def deductionsN0335 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,0,8) true)),
   .basic (.plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,2,8) true)),
   .basic (.plucker ⟨6,3,4,7,8⟩ (Bracket.fact (6,4,8) false)),
   .basic (.plucker ⟨6,3,5,7,8⟩ (Bracket.fact (6,5,8) false)),
   .basic (.plucker ⟨7,0,3,6,8⟩ (Bracket.fact (7,0,8) true)),
   .basic (.plucker ⟨7,2,3,6,8⟩ (Bracket.fact (7,2,8) true)),
   .basic (.plucker ⟨7,3,4,6,8⟩ (Bracket.fact (7,4,8) false)),
   .basic (.plucker ⟨7,3,5,6,8⟩ (Bracket.fact (7,5,8) false)),
   .basic (.plucker ⟨8,3,4,1,6⟩ (Bracket.fact (8,4,1) true)),
   .basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,7,9) true)),
   .basic (.via ⟨3,8,6,9,6,0⟩),
   .basic (.via ⟨0,6,1,7,0,9⟩),
   .basic (.via ⟨0,9,1,6,2,9⟩),
   .basic (.via ⟨0,6,1,7,2,9⟩),
   .basic (.via ⟨3,8,1,9,4,1⟩),
   .basic (.via ⟨3,8,6,9,4,6⟩),
   .basic (.via ⟨3,4,6,9,4,7⟩),
   .basic (.via ⟨3,4,6,9,5,6⟩),
   .basic (.via ⟨3,4,6,9,5,7⟩),
   .basic (.via ⟨4,7,8,6,7,9⟩)]

def signsN0335 : List SFact := (deductionsN0335.reverse.map TopDeduction.fact) ++ initialN0335

theorem traceN0335_checked : topReplay initialN0335 deductionsN0335 = some signsN0335 := by
  decide +kernel

def assumptionsN0336 : List SFact := [Bracket.fact (6,7,8) false]

def initialN0336 : List SFact := assumptionsN0336 ++ signsN0334

def deductionsN0336 : List TopDeduction := []

def signsN0336 : List SFact := (deductionsN0336.reverse.map TopDeduction.fact) ++ initialN0336

theorem traceN0336_checked : topReplay initialN0336 deductionsN0336 = some signsN0336 := by
  decide +kernel

def assumptionsN0337 : List SFact := [Bracket.fact (6,7,9) true]

def initialN0337 : List SFact := assumptionsN0337 ++ signsN0336

def deductionsN0337 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,2,3,7,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨6,3,4,7,9⟩ (Bracket.fact (6,4,9) false)),
   .basic (.plucker ⟨6,3,5,7,9⟩ (Bracket.fact (6,5,9) false)),
   .basic (.plucker ⟨6,3,7,8,9⟩ (Bracket.fact (6,8,9) false)),
   .basic (.plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨7,3,4,6,9⟩ (Bracket.fact (7,4,9) false)),
   .basic (.plucker ⟨7,3,5,6,9⟩ (Bracket.fact (7,5,9) false)),
   .basic (.plucker ⟨7,3,6,8,9⟩ (Bracket.fact (7,8,9) false)),
   .basic (.plucker ⟨9,3,4,1,6⟩ (Bracket.fact (9,4,1) true))]

def signsN0337 : List SFact := (deductionsN0337.reverse.map TopDeduction.fact) ++ initialN0337

theorem traceN0337_checked : topReplay initialN0337 deductionsN0337 = some signsN0337 := by
  decide +kernel

def assumptionsN0338 : List SFact := [Bracket.fact (6,7,9) false]

def initialN0338 : List SFact := assumptionsN0338 ++ signsN0336

def deductionsN0338 : List TopDeduction := []

def signsN0338 : List SFact := (deductionsN0338.reverse.map TopDeduction.fact) ++ initialN0338

theorem traceN0338_checked : topReplay initialN0338 deductionsN0338 = some signsN0338 := by
  decide +kernel

def assumptionsN0339 : List SFact := [Bracket.fact (6,8,9) true]

def initialN0339 : List SFact := assumptionsN0339 ++ signsN0338

def deductionsN0339 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,4,6) false)),
   .basic (.plucker ⟨8,3,5,6,9⟩ (Bracket.fact (8,5,6) false)),
   .basic (.plucker ⟨9,3,4,6,8⟩ (Bracket.fact (9,4,6) false)),
   .basic (.plucker ⟨9,3,5,6,8⟩ (Bracket.fact (9,5,6) false))]

def signsN0339 : List SFact := (deductionsN0339.reverse.map TopDeduction.fact) ++ initialN0339

theorem traceN0339_checked : topReplay initialN0339 deductionsN0339 = some signsN0339 := by
  decide +kernel

def assumptionsN0340 : List SFact := [Bracket.fact (7,8,9) true]

def initialN0340 : List SFact := assumptionsN0340 ++ signsN0339

def deductionsN0340 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,4,7) false)),
   .basic (.plucker ⟨8,3,5,7,9⟩ (Bracket.fact (8,5,7) false)),
   .basic (.plucker ⟨9,3,4,7,8⟩ (Bracket.fact (9,4,7) false)),
   .basic (.plucker ⟨9,3,5,7,8⟩ (Bracket.fact (9,5,7) false))]

def signsN0340 : List SFact := (deductionsN0340.reverse.map TopDeduction.fact) ++ initialN0340

theorem traceN0340_checked : topReplay initialN0340 deductionsN0340 = some signsN0340 := by
  decide +kernel

def assumptionsN0341 : List SFact := [Bracket.fact (7,8,9) false]

def initialN0341 : List SFact := assumptionsN0341 ++ signsN0339

def deductionsN0341 : List TopDeduction := []

def signsN0341 : List SFact := (deductionsN0341.reverse.map TopDeduction.fact) ++ initialN0341

theorem traceN0341_checked : topReplay initialN0341 deductionsN0341 = some signsN0341 := by
  decide +kernel

def assumptionsN0342 : List SFact := [Bracket.fact (6,8,9) false]

def initialN0342 : List SFact := assumptionsN0342 ++ signsN0338

def deductionsN0342 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) true))]

def signsN0342 : List SFact := (deductionsN0342.reverse.map TopDeduction.fact) ++ initialN0342

theorem traceN0342_checked : topReplay initialN0342 deductionsN0342 = some signsN0342 := by
  decide +kernel

def assumptionsN0343 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialN0343 : List SFact := assumptionsN0343 ++ signsN0293

def deductionsN0343 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,1,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,5,1,9⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,1,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.plucker ⟨8,2,5,1,9⟩ (Bracket.fact (8,2,5) false)),
   .basic (.plucker ⟨8,3,4,5,9⟩ (Bracket.fact (8,3,5) false)),
   .basic (.plucker ⟨8,3,5,1,6⟩ (Bracket.fact (8,5,6) true)),
   .basic (.plucker ⟨8,3,5,1,7⟩ (Bracket.fact (8,5,7) true)),
   .basic (.plucker ⟨8,3,5,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,5,7,9⟩ (Bracket.fact (8,7,9) true)),
   .basic (.plucker ⟨9,0,5,1,8⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,5,1,8⟩ (Bracket.fact (9,2,5) false)),
   .basic (.plucker ⟨9,3,4,5,8⟩ (Bracket.fact (9,3,5) false)),
   .basic (.plucker ⟨9,3,5,1,6⟩ (Bracket.fact (9,5,6) true)),
   .basic (.plucker ⟨9,3,5,1,7⟩ (Bracket.fact (9,5,7) true))]

def signsN0343 : List SFact := (deductionsN0343.reverse.map TopDeduction.fact) ++ initialN0343

theorem traceN0343_checked : topReplay initialN0343 deductionsN0343 = some signsN0343 := by
  decide +kernel

def assumptionsN0344 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialN0344 : List SFact := assumptionsN0344 ++ signsN0293

def deductionsN0344 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,1,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,1,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.plucker ⟨8,3,1,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) true))]

def signsN0344 : List SFact := (deductionsN0344.reverse.map TopDeduction.fact) ++ initialN0344

theorem traceN0344_checked : topReplay initialN0344 deductionsN0344 = some signsN0344 := by
  decide +kernel

def assumptionsN0345 : List SFact := [Bracket.fact (6,7,8) true]

def initialN0345 : List SFact := assumptionsN0345 ++ signsN0344

def deductionsN0345 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,0,8) true)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,0,7,8,9⟩ (Bracket.fact (6,7,9) true)),
   .basic (.plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,2,8) true)),
   .basic (.plucker ⟨6,2,3,7,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨6,3,4,7,8⟩ (Bracket.fact (6,4,8) false)),
   .basic (.plucker ⟨6,3,4,7,9⟩ (Bracket.fact (6,4,9) false)),
   .basic (.plucker ⟨6,3,5,7,8⟩ (Bracket.fact (6,5,8) false)),
   .basic (.plucker ⟨6,3,5,7,9⟩ (Bracket.fact (6,5,9) false)),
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

def signsN0345 : List SFact := (deductionsN0345.reverse.map TopDeduction.fact) ++ initialN0345

theorem traceN0345_checked : topReplay initialN0345 deductionsN0345 = some signsN0345 := by
  decide +kernel

def assumptionsN0346 : List SFact := [Bracket.fact (6,7,8) false]

def initialN0346 : List SFact := assumptionsN0346 ++ signsN0344

def deductionsN0346 : List TopDeduction := []

def signsN0346 : List SFact := (deductionsN0346.reverse.map TopDeduction.fact) ++ initialN0346

theorem traceN0346_checked : topReplay initialN0346 deductionsN0346 = some signsN0346 := by
  decide +kernel

def assumptionsN0347 : List SFact := [Bracket.fact (6,7,9) true]

def initialN0347 : List SFact := assumptionsN0347 ++ signsN0346

def deductionsN0347 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,2,3,7,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨6,3,4,7,9⟩ (Bracket.fact (6,4,9) false)),
   .basic (.plucker ⟨6,3,5,7,9⟩ (Bracket.fact (6,5,9) false)),
   .basic (.plucker ⟨7,0,3,6,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨7,3,4,6,9⟩ (Bracket.fact (7,4,9) false)),
   .basic (.plucker ⟨7,3,5,6,9⟩ (Bracket.fact (7,5,9) false)),
   .basic (.plucker ⟨9,3,4,1,6⟩ (Bracket.fact (9,4,1) true))]

def signsN0347 : List SFact := (deductionsN0347.reverse.map TopDeduction.fact) ++ initialN0347

theorem traceN0347_checked : topReplay initialN0347 deductionsN0347 = some signsN0347 := by
  decide +kernel

def assumptionsN0348 : List SFact := [Bracket.fact (6,7,9) false]

def initialN0348 : List SFact := assumptionsN0348 ++ signsN0346

def deductionsN0348 : List TopDeduction := []

def signsN0348 : List SFact := (deductionsN0348.reverse.map TopDeduction.fact) ++ initialN0348

theorem traceN0348_checked : topReplay initialN0348 deductionsN0348 = some signsN0348 := by
  decide +kernel

def assumptionsN0349 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0349 : List SFact := assumptionsN0349 ++ signsN0348

def deductionsN0349 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) false)),
   .basic (.plucker ⟨8,2,4,5,1⟩ (Bracket.fact (8,2,5) false)),
   .basic (.via ⟨3,4,6,9,4,0⟩),
   .basic (.via ⟨0,3,4,9,5,0⟩),
   .basic (.via ⟨3,4,6,9,4,2⟩),
   .basic (.via ⟨2,3,4,9,5,2⟩)]

def signsN0349 : List SFact := (deductionsN0349.reverse.map TopDeduction.fact) ++ initialN0349

theorem traceN0349_checked : topReplay initialN0349 deductionsN0349 = some signsN0349 := by
  decide +kernel

def assumptionsN0350 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0350 : List SFact := assumptionsN0350 ++ signsN0348

def deductionsN0350 : List TopDeduction :=
  [.basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,5,1,6⟩ (Bracket.fact (8,2,5) false)),
   .basic (.via ⟨3,4,8,9,5,0⟩),
   .basic (.via ⟨3,4,8,9,5,2⟩)]

def signsN0350 : List SFact := (deductionsN0350.reverse.map TopDeduction.fact) ++ initialN0350

theorem traceN0350_checked : topReplay initialN0350 deductionsN0350 = some signsN0350 := by
  decide +kernel

def assumptionsN0351 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0351 : List SFact := assumptionsN0351 ++ signsN0348

def deductionsN0351 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false))]

def signsN0351 : List SFact := (deductionsN0351.reverse.map TopDeduction.fact) ++ initialN0351

theorem traceN0351_checked : topReplay initialN0351 deductionsN0351 = some signsN0351 := by
  decide +kernel

def assumptionsN0352 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0352 : List SFact := assumptionsN0352 ++ signsN0351

def deductionsN0352 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) false)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) false)),
   .basic (.plucker ⟨9,2,4,5,1⟩ (Bracket.fact (9,2,5) false))]

def signsN0352 : List SFact := (deductionsN0352.reverse.map TopDeduction.fact) ++ initialN0352

theorem traceN0352_checked : topReplay initialN0352 deductionsN0352 = some signsN0352 := by
  decide +kernel

def assumptionsN0353 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0353 : List SFact := assumptionsN0353 ++ signsN0351

def deductionsN0353 : List TopDeduction :=
  [.basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨9,0,5,1,6⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,5,1,6⟩ (Bracket.fact (9,2,5) false))]

def signsN0353 : List SFact := (deductionsN0353.reverse.map TopDeduction.fact) ++ initialN0353

theorem traceN0353_checked : topReplay initialN0353 deductionsN0353 = some signsN0353 := by
  decide +kernel

def assumptionsN0354 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0354 : List SFact := assumptionsN0354 ++ signsN0353

def deductionsN0354 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) true)),
   .basic (.plucker ⟨4,3,1,7,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) false)),
   .basic (.via ⟨0,3,9,6,4,0⟩),
   .basic (.via ⟨2,3,9,6,4,2⟩)]

def signsN0354 : List SFact := (deductionsN0354.reverse.map TopDeduction.fact) ++ initialN0354

theorem traceN0354_checked : topReplay initialN0354 deductionsN0354 = some signsN0354 := by
  decide +kernel

def assumptionsN0355 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0355 : List SFact := assumptionsN0355 ++ signsN0353

def deductionsN0355 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,8) false))]

def signsN0355 : List SFact := (deductionsN0355.reverse.map TopDeduction.fact) ++ initialN0355

theorem traceN0355_checked : topReplay initialN0355 deductionsN0355 = some signsN0355 := by
  decide +kernel

def assumptionsN0356 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0356 : List SFact := assumptionsN0356 ++ signsN0353

def deductionsN0356 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,3,1,7,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) false)),
   .basic (.via ⟨0,3,9,6,4,0⟩)]

def signsN0356 : List SFact := (deductionsN0356.reverse.map TopDeduction.fact) ++ initialN0356

theorem traceN0356_checked : topReplay initialN0356 deductionsN0356 = some signsN0356 := by
  decide +kernel

def assumptionsN0357 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0357 : List SFact := assumptionsN0357 ++ signsN0353

def deductionsN0357 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨5,1,9,8,2,4⟩)]

def signsN0357 : List SFact := (deductionsN0357.reverse.map TopDeduction.fact) ++ initialN0357

theorem traceN0357_checked : topReplay initialN0357 deductionsN0357 = some signsN0357 := by
  decide +kernel

def assumptionsN0358 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0358 : List SFact := assumptionsN0358 ++ signsN0353

def deductionsN0358 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,7,9⟩ (Bracket.fact (4,1,9) true))]

def signsN0358 : List SFact := (deductionsN0358.reverse.map TopDeduction.fact) ++ initialN0358

theorem traceN0358_checked : topReplay initialN0358 deductionsN0358 = some signsN0358 := by
  decide +kernel

def assumptionsN0359 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0359 : List SFact := assumptionsN0359 ++ signsN0353

def deductionsN0359 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨5,1,9,8,0,4⟩),
   .basic (.via ⟨5,1,9,8,2,4⟩)]

def signsN0359 : List SFact := (deductionsN0359.reverse.map TopDeduction.fact) ++ initialN0359

theorem traceN0359_checked : topReplay initialN0359 deductionsN0359 = some signsN0359 := by
  decide +kernel

def assumptionsN0360 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0360 : List SFact := assumptionsN0360 ++ signsN0351

def deductionsN0360 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false))]

def signsN0360 : List SFact := (deductionsN0360.reverse.map TopDeduction.fact) ++ initialN0360

theorem traceN0360_checked : topReplay initialN0360 deductionsN0360 = some signsN0360 := by
  decide +kernel

def assumptionsN0361 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0361 : List SFact := assumptionsN0361 ++ signsN0351

def deductionsN0361 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false))]

def signsN0361 : List SFact := (deductionsN0361.reverse.map TopDeduction.fact) ++ initialN0361

theorem traceN0361_checked : topReplay initialN0361 deductionsN0361 = some signsN0361 := by
  decide +kernel

def assumptionsN0362 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0362 : List SFact := assumptionsN0362 ++ signsN0351

def deductionsN0362 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨9,0,5,1,6⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨5,1,6,8,2,4⟩)]

def signsN0362 : List SFact := (deductionsN0362.reverse.map TopDeduction.fact) ++ initialN0362

theorem traceN0362_checked : topReplay initialN0362 deductionsN0362 = some signsN0362 := by
  decide +kernel

def assumptionsN0363 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0363 : List SFact := assumptionsN0363 ++ signsN0351

def deductionsN0363 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,6⟩ (Bracket.fact (9,2,5) true)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨5,1,6,8,2,4⟩),
   .basic (.via ⟨0,6,1,7,2,5⟩),
   .basic (.via ⟨5,1,6,8,2,5⟩)]

def signsN0363 : List SFact := (deductionsN0363.reverse.map TopDeduction.fact) ++ initialN0363

theorem traceN0363_checked : topReplay initialN0363 deductionsN0363 = some signsN0363 := by
  decide +kernel

def assumptionsN0364 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0364 : List SFact := assumptionsN0364 ++ signsN0351

def deductionsN0364 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true))]

def signsN0364 : List SFact := (deductionsN0364.reverse.map TopDeduction.fact) ++ initialN0364

theorem traceN0364_checked : topReplay initialN0364 deductionsN0364 = some signsN0364 := by
  decide +kernel

def assumptionsN0365 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0365 : List SFact := assumptionsN0365 ++ signsN0351

def deductionsN0365 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨5,1,6,8,0,4⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨5,1,6,8,2,4⟩)]

def signsN0365 : List SFact := (deductionsN0365.reverse.map TopDeduction.fact) ++ initialN0365

theorem traceN0365_checked : topReplay initialN0365 deductionsN0365 = some signsN0365 := by
  decide +kernel

def assumptionsN0366 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0366 : List SFact := assumptionsN0366 ++ signsN0351

def deductionsN0366 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,0,3,5,6⟩ (Bracket.fact (9,0,5) true)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,6⟩ (Bracket.fact (9,2,5) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨5,1,6,8,0,4⟩),
   .basic (.via ⟨0,6,1,7,0,5⟩),
   .basic (.via ⟨5,1,6,8,0,5⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨0,5,1,8,2,4⟩),
   .basic (.via ⟨0,5,1,7,2,5⟩),
   .basic (.via ⟨0,5,1,8,2,5⟩)]

def signsN0366 : List SFact := (deductionsN0366.reverse.map TopDeduction.fact) ++ initialN0366

theorem traceN0366_checked : topReplay initialN0366 deductionsN0366 = some signsN0366 := by
  decide +kernel

def assumptionsN0367 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0367 : List SFact := assumptionsN0367 ++ signsN0348

def deductionsN0367 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨3,4,6,9,4,0⟩),
   .basic (.via ⟨0,3,4,9,5,0⟩)]

def signsN0367 : List SFact := (deductionsN0367.reverse.map TopDeduction.fact) ++ initialN0367

theorem traceN0367_checked : topReplay initialN0367 deductionsN0367 = some signsN0367 := by
  decide +kernel

def assumptionsN0368 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0368 : List SFact := assumptionsN0368 ++ signsN0348

def deductionsN0368 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.via ⟨3,4,8,9,5,0⟩),
   .basic (.via ⟨0,6,1,7,2,4⟩)]

def signsN0368 : List SFact := (deductionsN0368.reverse.map TopDeduction.fact) ++ initialN0368

theorem traceN0368_checked : topReplay initialN0368 deductionsN0368 = some signsN0368 := by
  decide +kernel

def assumptionsN0369 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0369 : List SFact := assumptionsN0369 ++ signsN0348

def deductionsN0369 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨0,6,1,7,2,5⟩)]

def signsN0369 : List SFact := (deductionsN0369.reverse.map TopDeduction.fact) ++ initialN0369

theorem traceN0369_checked : topReplay initialN0369 deductionsN0369 = some signsN0369 := by
  decide +kernel

def assumptionsN0370 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0370 : List SFact := assumptionsN0370 ++ signsN0348

def deductionsN0370 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨0,2,6,8,9⟩ (Bracket.fact (0,6,9) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true))]

def signsN0370 : List SFact := (deductionsN0370.reverse.map TopDeduction.fact) ++ initialN0370

theorem traceN0370_checked : topReplay initialN0370 deductionsN0370 = some signsN0370 := by
  decide +kernel

def assumptionsN0371 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0371 : List SFact := assumptionsN0371 ++ signsN0348

def deductionsN0371 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨0,2,6,8,9⟩ (Bracket.fact (0,6,9) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩)]

def signsN0371 : List SFact := (deductionsN0371.reverse.map TopDeduction.fact) ++ initialN0371

theorem traceN0371_checked : topReplay initialN0371 deductionsN0371 = some signsN0371 := by
  decide +kernel

def assumptionsN0372 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0372 : List SFact := assumptionsN0372 ++ signsN0348

def deductionsN0372 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨0,2,6,8,9⟩ (Bracket.fact (0,6,9) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,5,6⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨0,6,1,7,0,5⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨0,5,1,7,2,5⟩)]

def signsN0372 : List SFact := (deductionsN0372.reverse.map TopDeduction.fact) ++ initialN0372

theorem traceN0372_checked : topReplay initialN0372 deductionsN0372 = some signsN0372 := by
  decide +kernel

def assumptionsN0373 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialN0373 : List SFact := assumptionsN0373 ++ signsN0293

def deductionsN0373 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,1,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,1,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.plucker ⟨8,3,4,1,9⟩ (Bracket.fact (8,4,1) false)),
   .basic (.plucker ⟨8,3,1,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) true)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,0,4,1,8⟩ (Bracket.fact (9,4,1) false)),
   .basic (.plucker ⟨9,2,3,4,1⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,3,4,1,6⟩ (Bracket.fact (9,4,6) false)),
   .basic (.plucker ⟨9,3,4,1,7⟩ (Bracket.fact (9,4,7) false)),
   .basic (.via ⟨4,5,1,8,0,4⟩),
   .basic (.via ⟨4,5,1,8,2,4⟩),
   .basic (.via ⟨1,0,3,6,4,8⟩),
   .basic (.via ⟨1,0,3,7,4,8⟩),
   .basic (.via ⟨3,4,7,6,8,7⟩),
   .basic (.via ⟨3,4,7,6,9,7⟩)]

def signsN0373 : List SFact := (deductionsN0373.reverse.map TopDeduction.fact) ++ initialN0373

theorem traceN0373_checked : topReplay initialN0373 deductionsN0373 = some signsN0373 := by
  decide +kernel

end Heilbronn.Ten.SixBoundary.ExactHull
