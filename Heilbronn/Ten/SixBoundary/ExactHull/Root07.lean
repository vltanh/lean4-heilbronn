module

public import Heilbronn.Ten.SixBoundary.ExactHull.Setting
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometricLeaves06
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometricLeaves07
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometricLeaves08
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows28
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows29
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows30
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows31
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows32
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows33
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows34
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows35
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows36
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows37

/-! Exhaustive replay of the lower-line roots, upper words and cross words. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cover SignTrace
open TwoLowerSide (vertices no_alternation)
open TwoLowerCaps (topReplay_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

section

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => vertices a h b c e f X

theorem completeN0415 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0414)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0415 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0415,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0415_checked
  exact geometryN0415 p.lower hs

theorem completeN0416 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0414)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0416 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0416,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0416_checked
  exact geometryN0416 p hP hQ hs

theorem completeN0417 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0414)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0417 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0417,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0417_checked
  exact geometryN0417 p hP hQ hs

theorem completeN0419 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0418)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0419 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0419,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0419_checked
  exact geometryN0419 p.lower hs

theorem completeN0420 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0418)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0420 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0420,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0420_checked
  exact geometryN0420 p hP hQ hs

theorem completeN0421 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0418)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0421 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0421,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0421_checked
  exact geometryN0421 p hP hQ hs

theorem completeN0422 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0418)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0422 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0422,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0422_checked
  exact geometryN0422 p hP hQ hs

theorem completeN0424 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0423)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0424 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0424,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0424_checked
  exact geometryN0424 p hP hQ hs

theorem completeN0426 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0425)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0426 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0426,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0426_checked
  exact geometryN0426 p hP hQ hs

theorem completeN0427 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0425)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0427 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0427,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0427_checked
  exact geometryN0427 p hP hQ hs

theorem completeN0428 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0425)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0428 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0428,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0428_checked
  exact geometryN0428 p.lower hs

theorem completeN0429 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0425)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0429 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0429,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0429_checked
  exact geometryN0429 p hP hQ hs

theorem completeN0430 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0425)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0430 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0430,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0430_checked
  exact geometryN0430 p.lower hs

theorem completeN0431 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0425)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0431 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0431,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0431_checked
  exact geometryN0431 p.lower hs

theorem completeN0432 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0425)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0432 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0432,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0432_checked
  exact geometryN0432 p hP hQ hs

theorem completeN0433 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0425)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0433 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0433,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0433_checked
  exact geometryN0433 p.lower hs

theorem completeN0434 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0425)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0434 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0434,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0434_checked
  exact geometryN0434 p.lower hs

theorem completeN0425 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0423)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0425 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0425,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0425_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0434 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0433 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sEQR sFQR
        · exact completeN0432 p hP hQ hs sAQR sBQR sEQR sFQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sBQR (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sBQR (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sBQR (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sBQR (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0431 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0430 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact completeN0429 p hP hQ hs sAQR sBQR sEQR sFQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0428 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0427 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact completeN0426 p hP hQ hs sAQR sBQR sEQR sFQR

theorem completeN0435 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0423)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0435 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0435,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0435_checked
  exact geometryN0435 p hP hQ hs

theorem completeN0436 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0423)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0436 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0436,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0436_checked
  exact geometryN0436 p hP hQ hs

theorem completeN0437 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0423)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0437 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0437,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0437_checked
  exact geometryN0437 p.lower hs

theorem completeN0438 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0423)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0438 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0438,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0438_checked
  exact geometryN0438 p.lower hs

theorem completeN0423 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0418)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0423 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0423,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0423_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeN0438 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0437 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sBQS (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sBQS (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sBQS (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sBQS (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeN0436 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0435 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeN0425 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0424 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS

theorem completeN0439 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0418)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0439 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0439,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0439_checked
  exact geometryN0439 p hP hQ hs

theorem completeN0418 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0414)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0418 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0418,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0418_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeN0439 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0423 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sEPS sFPS
        · exact completeN0422 p hP hQ hs sAPS sBPS sEPS sFPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sBPS (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sBPS (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sBPS (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sBPS (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeN0421 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0420 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact completeN0419 p hP hQ hs sAPS sBPS sEPS sFPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS

theorem completeN0440 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0414)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0440 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0440,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0440_checked
  exact geometryN0440 p.lower hs

theorem completeN0441 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0414)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0441 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0441,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0441_checked
  exact geometryN0441 p.lower hs

theorem completeN0414 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0413)
    (gPRS : OrientHolds true (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0414 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0414,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) true gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0414_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0441 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0440 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact completeN0418 p hP hQ hs sAPR sBPR sEPR sFPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0417 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0416 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact completeN0415 p hP hQ hs sAPR sBPR sEPR sFPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBPR

theorem completeN0442 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0413)
    (gPRS : OrientHolds false (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0442 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0442,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) false gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0442_checked
  exact geometryN0442 p.lower hs

theorem completeN0413 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0412)
    (gPQS : OrientHolds true (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0413 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0413,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) true gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0413_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPRS | sPRS
  · exact completeN0442 p hP hQ hs sPRS
  · exact completeN0414 p hP hQ hs sPRS

theorem completeN0443 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0412)
    (gPQS : OrientHolds false (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0443 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0443,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) false gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0443_checked
  exact geometryN0443 p.lower hs

theorem completeN0412 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0411)
    (gPQR : OrientHolds true (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0412 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0412,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) true gPQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0412_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQS | sPQS
  · exact completeN0443 p hP hQ hs sPQS
  · exact completeN0413 p hP hQ hs sPQS

theorem completeN0445 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0444)
    (gPQS : OrientHolds true (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0445 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0445,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) true gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0445_checked
  exact geometryN0445 p.lower hs

theorem completeN0446 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0444)
    (gPQS : OrientHolds false (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0446 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0446,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) false gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0446_checked
  exact geometryN0446 p.lower hs

theorem completeN0444 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0411)
    (gPQR : OrientHolds false (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0444 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0444,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) false gPQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0444_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQS | sPQS
  · exact completeN0446 p hP hQ hs sPQS
  · exact completeN0445 p hP hQ hs sPQS

theorem completeN0411 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0410)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0411 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0411,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0411_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQR | sPQR
  · exact completeN0444 p hP hQ hs sPQR
  · exact completeN0412 p hP hQ hs sPQR

theorem completeN0451 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0450)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0451 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0451,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0451_checked
  exact geometryN0451 p hP hQ hs

theorem completeN0452 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0450)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0452 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0452,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0452_checked
  exact geometryN0452 p hP hQ hs

theorem completeN0453 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0450)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0453 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0453,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0453_checked
  exact geometryN0453 p hP hQ hs

theorem completeN0454 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0450)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0454 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0454,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0454_checked
  exact geometryN0454 p.lower hs

theorem completeN0450 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0449)
    (gPRS : OrientHolds true (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0450 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0450,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) true gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0450_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0454 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0453 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0452 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0451 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBPR

theorem completeN0456 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0455)
    (gQRS : OrientHolds true (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0456 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0456,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) true gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0456_checked
  exact geometryN0456 p hP hQ hs

theorem completeN0457 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0455)
    (gQRS : OrientHolds false (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0457 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0457,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) false gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0457_checked
  exact geometryN0457 p hP hQ hs

theorem completeN0455 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0449)
    (gPRS : OrientHolds false (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0455 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0455,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) false gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0455_checked
  rcases lt_or_gt_of_ne (p.noncollinear 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sQRS | sQRS
  · exact completeN0457 p hP hQ hs sQRS
  · exact completeN0456 p hP hQ hs sQRS

theorem completeN0449 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0448)
    (gPQS : OrientHolds true (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0449 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0449,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) true gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0449_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPRS | sPRS
  · exact completeN0455 p hP hQ hs sPRS
  · exact completeN0450 p hP hQ hs sPRS

theorem completeN0458 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0448)
    (gPQS : OrientHolds false (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0458 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0458,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) false gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0458_checked
  exact geometryN0458 p hP hQ hs

theorem completeN0448 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0447)
    (gPQR : OrientHolds true (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0448 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0448,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) true gPQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0448_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQS | sPQS
  · exact completeN0458 p hP hQ hs sPQS
  · exact completeN0449 p hP hQ hs sPQS

theorem completeN0459 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0447)
    (gPQR : OrientHolds false (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0459 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0459,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) false gPQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0459_checked
  exact geometryN0459 p.lower hs

theorem completeN0447 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0410)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0447 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0447,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0447_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQR | sPQR
  · exact completeN0459 p hP hQ hs sPQR
  · exact completeN0448 p hP hQ hs sPQR

theorem completeN0463 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0462)
    (gPRS : OrientHolds true (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0463 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0463,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) true gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0463_checked
  exact geometryN0463 p hP hQ hs

theorem completeN0465 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0464)
    (gQRS : OrientHolds true (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0465 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0465,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) true gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0465_checked
  exact geometryN0465 p hP hQ hs

theorem completeN0467 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0466)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0467 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0467,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0467_checked
  exact geometryN0467 p.lower hs

theorem completeN0468 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0466)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0468 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0468,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0468_checked
  exact geometryN0468 p.lower hs

theorem completeN0469 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0466)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0469 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0469,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0469_checked
  exact geometryN0469 p.lower hs

theorem completeN0470 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0466)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0470 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0470,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0470_checked
  exact geometryN0470 p.lower hs

theorem completeN0471 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0466)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0471 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0471,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0471_checked
  exact geometryN0471 p.lower hs

theorem completeN0472 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0466)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0472 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0472,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0472_checked
  exact geometryN0472 p hP hQ hs

theorem completeN0466 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0464)
    (gQRS : OrientHolds false (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0466 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0466,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) false gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0466_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0472 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0471 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact completeN0470 p hP hQ hs sAPR sBPR sEPR sFPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0469 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0468 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact completeN0467 p hP hQ hs sAPR sBPR sEPR sFPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBPR

theorem completeN0464 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0462)
    (gPRS : OrientHolds false (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0464 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0464,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) false gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0464_checked
  rcases lt_or_gt_of_ne (p.noncollinear 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sQRS | sQRS
  · exact completeN0466 p hP hQ hs sQRS
  · exact completeN0465 p hP hQ hs sQRS

theorem completeN0462 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0461)
    (gPQS : OrientHolds true (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0462 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0462,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) true gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0462_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPRS | sPRS
  · exact completeN0464 p hP hQ hs sPRS
  · exact completeN0463 p hP hQ hs sPRS

theorem completeN0473 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0461)
    (gPQS : OrientHolds false (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0473 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0473,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) false gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0473_checked
  exact geometryN0473 p hP hQ hs

theorem completeN0461 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0460)
    (gPQR : OrientHolds true (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0461 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0461,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) true gPQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0461_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQS | sPQS
  · exact completeN0473 p hP hQ hs sPQS
  · exact completeN0462 p hP hQ hs sPQS

theorem completeN0474 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0460)
    (gPQR : OrientHolds false (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0474 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0474,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) false gPQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0474_checked
  exact geometryN0474 p.lower hs

theorem completeN0460 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0410)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0460 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0460,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0460_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQR | sPQR
  · exact completeN0474 p hP hQ hs sPQR
  · exact completeN0461 p hP hQ hs sPQR

theorem completeN0475 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0410)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0475 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0475,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0475_checked
  exact geometryN0475 p hP hQ hs

theorem completeN0479 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0478)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0479 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0479,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0479_checked
  exact geometryN0479 p.lower hs

theorem completeN0480 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0478)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0480 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0480,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0480_checked
  exact geometryN0480 p hP hQ hs

theorem completeN0483 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0482)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0483 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0483,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0483_checked
  exact geometryN0483 p.lower hs

theorem completeN0484 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0482)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0484 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0484,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0484_checked
  exact geometryN0484 p hP hQ hs

theorem completeN0485 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0482)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0485 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0485,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0485_checked
  exact geometryN0485 p hP hQ hs

theorem completeN0487 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0486)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0487 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0487,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0487_checked
  exact geometryN0487 p hP hQ hs

theorem completeN0488 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0486)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0488 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0488,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0488_checked
  exact geometryN0488 p hP hQ hs

theorem completeN0489 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0486)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0489 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0489,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0489_checked
  exact geometryN0489 p hP hQ hs

theorem completeN0490 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0486)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0490 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0490,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0490_checked
  exact geometryN0490 p hP hQ hs

theorem completeN0491 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0486)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0491 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0491,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0491_checked
  exact geometryN0491 p hP hQ hs

theorem completeN0492 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0486)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0492 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0492,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0492_checked
  exact geometryN0492 p.lower hs

theorem completeN0493 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0486)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0493 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0493,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0493_checked
  exact geometryN0493 p hP hQ hs

theorem completeN0494 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0486)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0494 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0494,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0494_checked
  exact geometryN0494 p.lower hs

theorem completeN0495 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0486)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0495 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0495,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0495_checked
  exact geometryN0495 p.lower hs

theorem completeN0486 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0482)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0486 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0486,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0486_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeN0495 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0494 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sEQS sFQS
        · exact completeN0493 p hP hQ hs sAQS sBQS sEQS sFQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sBQS (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sBQS (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sBQS (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sBQS (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeN0492 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0491 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact completeN0490 p hP hQ hs sAQS sBQS sEQS sFQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeN0489 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0488 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact completeN0487 p hP hQ hs sAQS sBQS sEQS sFQS

theorem completeN0496 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0482)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0496 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0496,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0496_checked
  exact geometryN0496 p hP hQ hs

theorem completeN0497 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0482)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0497 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0497,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0497_checked
  exact geometryN0497 p.lower hs

theorem completeN0482 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0481)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0482 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0482,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0482_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeN0497 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0496 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sEPS sFPS
        · exact completeN0486 p hP hQ hs sAPS sBPS sEPS sFPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sBPS (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sBPS (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sBPS (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sBPS (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeN0485 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0484 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact completeN0483 p hP hQ hs sAPS sBPS sEPS sFPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS

theorem completeN0498 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0481)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0498 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0498,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0498_checked
  exact geometryN0498 p hP hQ hs

theorem completeN0481 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0478)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0481 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0481,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0481_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sAQR.le) (show OrientHolds true (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sAQR.le) (show OrientHolds true (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sEQR sFQR
        · exact (not_lt_of_ge sAQR.le) (show OrientHolds true (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel))
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sBQR (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sBQR (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sBQR (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sBQR (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0498 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0482 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR

theorem completeN0499 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0478)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0499 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0499,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0499_checked
  exact geometryN0499 p hP hQ hs

theorem completeN0502 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0501)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0502 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0502,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0502_checked
  exact geometryN0502 p hP hQ hs

theorem completeN0504 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0503)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0504 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0504,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0504_checked
  exact geometryN0504 p hP hQ hs

theorem completeN0505 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0503)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0505 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0505,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0505_checked
  exact geometryN0505 p hP hQ hs

theorem completeN0506 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0503)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0506 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0506,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0506_checked
  exact geometryN0506 p.lower hs

theorem completeN0507 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0503)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0507 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0507,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0507_checked
  exact geometryN0507 p hP hQ hs

theorem completeN0508 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0503)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0508 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0508,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0508_checked
  exact geometryN0508 p hP hQ hs

theorem completeN0509 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0503)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0509 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0509,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0509_checked
  exact geometryN0509 p.lower hs

theorem completeN0510 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0503)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0510 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0510,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0510_checked
  exact geometryN0510 p hP hQ hs

theorem completeN0511 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0503)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0511 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0511,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0511_checked
  exact geometryN0511 p.lower hs

theorem completeN0512 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0503)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0512 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0512,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0512_checked
  exact geometryN0512 p.lower hs

theorem completeN0503 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0501)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0503 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0503,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0503_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeN0512 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0511 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sEQS sFQS
        · exact completeN0510 p hP hQ hs sAQS sBQS sEQS sFQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sBQS (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sBQS (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sBQS (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sBQS (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeN0509 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0508 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact completeN0507 p hP hQ hs sAQS sBQS sEQS sFQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeN0506 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0505 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact completeN0504 p hP hQ hs sAQS sBQS sEQS sFQS

theorem completeN0513 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0501)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0513 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0513,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0513_checked
  exact geometryN0513 p hP hQ hs

theorem completeN0514 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0501)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0514 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0514,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0514_checked
  exact geometryN0514 p hP hQ hs

theorem completeN0515 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0501)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0515 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0515,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0515_checked
  exact geometryN0515 p hP hQ hs

theorem completeN0516 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0501)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0516 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0516,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0516_checked
  exact geometryN0516 p.lower hs

theorem completeN0501 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0500)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0501 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0501,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0501_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0516 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0515 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sBQR (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sBQR (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sBQR (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sBQR (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0514 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0513 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0503 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0502 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR

theorem completeN0517 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0500)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0517 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0517,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0517_checked
  exact geometryN0517 p hP hQ hs

theorem completeN0500 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0478)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0500 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0500,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0500_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0517 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sEPS sFPS
        · exact completeN0501 p hP hQ hs sAPS sBPS sEPS sFPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sBPS (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sBPS (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sBPS (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sBPS (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAPS

theorem completeN0521 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0520)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0521 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0521,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0521_checked
  exact geometryN0521 p hP hQ hs

theorem completeN0522 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0520)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0522 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0522,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0522_checked
  exact geometryN0522 p hP hQ hs

theorem completeN0523 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0520)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0523 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0523,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0523_checked
  exact geometryN0523 p hP hQ hs

theorem completeN0524 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0520)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0524 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0524,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0524_checked
  exact geometryN0524 p hP hQ hs

theorem completeN0525 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0520)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0525 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0525,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0525_checked
  exact geometryN0525 p hP hQ hs

theorem completeN0526 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0520)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0526 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0526,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0526_checked
  exact geometryN0526 p.lower hs

theorem completeN0527 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0520)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0527 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0527,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0527_checked
  exact geometryN0527 p hP hQ hs

theorem completeN0528 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0520)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0528 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0528,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0528_checked
  exact geometryN0528 p.lower hs

theorem completeN0529 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0520)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0529 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0529,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0529_checked
  exact geometryN0529 p.lower hs

theorem completeN0520 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0519)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0520 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0520,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0520_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeN0529 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0528 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sEQS sFQS
        · exact completeN0527 p hP hQ hs sAQS sBQS sEQS sFQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sBQS (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sBQS (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sBQS (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sBQS (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeN0526 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0525 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact completeN0524 p hP hQ hs sAQS sBQS sEQS sFQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeN0523 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0522 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact completeN0521 p hP hQ hs sAQS sBQS sEQS sFQS

theorem completeN0530 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0519)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0530 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0530,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0530_checked
  exact geometryN0530 p hP hQ hs

theorem completeN0531 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0519)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0531 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0531,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0531_checked
  exact geometryN0531 p.lower hs

theorem completeN0519 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0518)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0519 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0519,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0519_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0531 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sBQR (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sBQR (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sBQR (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sBQR (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0530 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0520 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR

theorem completeN0532 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0518)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0532 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0532,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0532_checked
  exact geometryN0532 p hP hQ hs

theorem completeN0533 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0518)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0533 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0533,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0533_checked
  exact geometryN0533 p.lower hs

theorem completeN0518 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0478)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0518 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0518,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0518_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeN0533 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0532 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sEPS sFPS
        · exact completeN0519 p hP hQ hs sAPS sBPS sEPS sFPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sBPS (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sBPS (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sBPS (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sBPS (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAPS

theorem completeN0478 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0477)
    (gPQS : OrientHolds true (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0478 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0478,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) true gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0478_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0518 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0500 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact completeN0499 p hP hQ hs sAPR sBPR sEPR sFPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0481 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0480 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact completeN0479 p hP hQ hs sAPR sBPR sEPR sFPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBPR

theorem completeN0535 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0534)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0535 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0535,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0535_checked
  exact geometryN0535 p.lower hs

theorem completeN0536 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0534)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0536 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0536,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0536_checked
  exact geometryN0536 p.lower hs

theorem completeN0537 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0534)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0537 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0537,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0537_checked
  exact geometryN0537 p hP hQ hs

theorem completeN0538 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0534)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0538 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0538,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0538_checked
  exact geometryN0538 p.lower hs

theorem completeN0539 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0534)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0539 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0539,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0539_checked
  exact geometryN0539 p hP hQ hs

theorem completeN0540 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0534)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0540 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0540,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0540_checked
  exact geometryN0540 p hP hQ hs

theorem completeN0534 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0477)
    (gPQS : OrientHolds false (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0534 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0534,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) false gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0534_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0540 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0539 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact completeN0538 p hP hQ hs sAPR sBPR sEPR sFPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sBPR (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0537 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0536 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact completeN0535 p hP hQ hs sAPR sBPR sEPR sFPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBPR

theorem completeN0477 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0476)
    (gPQR : OrientHolds true (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0477 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0477,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) true gPQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0477_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQS | sPQS
  · exact completeN0534 p hP hQ hs sPQS
  · exact completeN0478 p hP hQ hs sPQS

theorem completeN0541 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0476)
    (gPQR : OrientHolds false (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0541 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0541,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) false gPQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0541_checked
  exact geometryN0541 p.lower hs

theorem completeN0476 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0410)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0476 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0476,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0476_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQR | sPQR
  · exact completeN0541 p hP hQ hs sPQR
  · exact completeN0477 p hP hQ hs sPQR

theorem completeN0542 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0410)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0542 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0542,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0542_checked
  exact geometryN0542 p hP hQ hs

theorem completeN0410 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    (sHRS : OrientHolds false (Bracket.eval W (1,8,9))) : False := by
  have hall : AllHold (SFact.Holds W) initialN0410 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0410,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0410_checked
  rcases lt_or_gt_of_ne (p.noncollinear 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCRS | sCRS
  · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
    · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
      · exact p.not_upper_uniform false sHRS sCRS sERS sFRS
      · exact completeN0542 p hP hQ hs sHRS sCRS sERS sFRS
    · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
      · exact completeN0475 p hP hQ hs sHRS sCRS sERS sFRS
      · exact completeN0476 p hP hQ hs sHRS sCRS sERS sFRS
  · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
    · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
      · exact completeN0411 p hP hQ hs sHRS sCRS sERS sFRS
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
          false sHRS sCRS sERS sFRS
    · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
      · exact completeN0447 p hP hQ hs sHRS sCRS sERS sFRS
      · exact completeN0460 p hP hQ hs sHRS sCRS sERS sFRS

end

end Heilbronn.Ten.SixBoundary.ExactHull
