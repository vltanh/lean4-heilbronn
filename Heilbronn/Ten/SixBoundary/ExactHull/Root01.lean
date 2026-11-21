module

public import Heilbronn.Ten.SixBoundary.ExactHull.Setting
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometricLeaves01
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometricLeaves02
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometricLeaves03
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometricLeaves04
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometricLeaves05
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows01
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows02
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows03
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows04
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows05
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows06
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows07
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows08
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows09
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows10
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows11
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows12
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows13
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows14
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows15
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows16
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows17
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows18
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows19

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

theorem completeN0005 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0004)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0005 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0005,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0005_checked
  exact geometryN0005 p.lower hs

theorem completeN0007 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0006)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0007 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0007,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0007_checked
  exact geometryN0007 p.lower hs

theorem completeN0008 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0006)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0008 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0008,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0008_checked
  exact geometryN0008 p.lower hs

theorem completeN0010 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0009)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0010 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0010,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0010_checked
  exact geometryN0010 p.lower hs

theorem completeN0011 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0009)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0011 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0011,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0011_checked
  exact geometryN0011 p hP hQ hs

theorem completeN0012 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0009)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0012 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0012,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0012_checked
  exact geometryN0012 p.lower hs

theorem completeN0013 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0009)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0013 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0013,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0013_checked
  exact geometryN0013 p hP hQ hs

theorem completeN0014 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0009)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0014 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0014,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0014_checked
  exact geometryN0014 p hP hQ hs

theorem completeN0015 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0009)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0015 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0015,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0015_checked
  exact geometryN0015 p hP hQ hs

theorem completeN0009 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0006)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0009 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0009,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0009_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0015 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sEQS sFQS
        · exact completeN0014 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0013 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact completeN0012 p hP hQ hs sAQS sBQS sEQS sFQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0011 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact completeN0010 p hP hQ hs sAQS sBQS sEQS sFQS

theorem completeN0006 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0004)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0006 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0006,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0006_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sEQR.le) (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sEQR.le) (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sEQR sFQR
        · exact completeN0009 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact (not_lt_of_ge sEQR.le) (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sEQR.le) (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact completeN0008 p hP hQ hs sAQR sBQR sEQR sFQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sEQR.le) (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sEQR.le) (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact completeN0007 p hP hQ hs sAQR sBQR sEQR sFQR

theorem completeN0017 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0016)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0017 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0017,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0017_checked
  exact geometryN0017 p.lower hs

theorem completeN0018 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0016)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0018 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0018,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0018_checked
  exact geometryN0018 p.lower hs

theorem completeN0020 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0019)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0020 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0020,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0020_checked
  exact geometryN0020 p.lower hs

theorem completeN0021 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0019)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0021 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0021,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0021_checked
  exact geometryN0021 p.lower hs

theorem completeN0022 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0019)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0022 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0022,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0022_checked
  exact geometryN0022 p hP hQ hs

theorem completeN0023 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0019)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0023 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0023,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0023_checked
  exact geometryN0023 p.lower hs

theorem completeN0024 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0019)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0024 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0024,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0024_checked
  exact geometryN0024 p.lower hs

theorem completeN0025 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0019)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0025 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0025,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0025_checked
  exact geometryN0025 p hP hQ hs

theorem completeN0026 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0019)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0026 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0026,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0026_checked
  exact geometryN0026 p hP hQ hs

theorem completeN0027 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0019)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0027 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0027,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0027_checked
  exact geometryN0027 p hP hQ hs

theorem completeN0028 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0019)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0028 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0028,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0028_checked
  exact geometryN0028 p hP hQ hs

theorem completeN0019 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0016)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0019 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0019,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0019_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeN0028 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0027 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sEQS sFQS
        · exact completeN0026 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact completeN0025 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0024 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact completeN0023 p hP hQ hs sAQS sBQS sEQS sFQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeN0022 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0021 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact completeN0020 p hP hQ hs sAQS sBQS sEQS sFQS

theorem completeN0016 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0004)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0016 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0016,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0016_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sEQR.le) (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sEQR.le) (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sEQR sFQR
        · exact completeN0019 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact (not_lt_of_ge sEQR.le) (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sEQR.le) (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact completeN0018 p hP hQ hs sAQR sBQR sEQR sFQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sEQR.le) (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sEQR.le) (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact completeN0017 p hP hQ hs sAQR sBQR sEQR sFQR

theorem completeN0004 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0003)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0004 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0004,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0004_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sAPS.le) (show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sAPS.le) (show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sEPS sFPS
        · exact (not_lt_of_ge sAPS.le) (show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))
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
        · exact (not_lt_of_ge sBPS.le) (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sBPS.le) (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact (not_lt_of_ge sBPS.le) (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel))
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeN0016 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0006 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact completeN0005 p hP hQ hs sAPS sBPS sEPS sFPS

theorem completeN0030 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0029)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0030 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0030,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0030_checked
  exact geometryN0030 p hP hQ hs

theorem completeN0032 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0031)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0032 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0032,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0032_checked
  exact geometryN0032 p.lower hs

theorem completeN0033 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0031)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0033 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0033,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0033_checked
  exact geometryN0033 p hP hQ hs

theorem completeN0034 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0031)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0034 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0034,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0034_checked
  exact geometryN0034 p.lower hs

theorem completeN0035 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0031)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0035 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0035,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0035_checked
  exact geometryN0035 p.lower hs

theorem completeN0036 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0031)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0036 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0036,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0036_checked
  exact geometryN0036 p hP hQ hs

theorem completeN0037 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0031)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0037 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0037,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0037_checked
  exact geometryN0037 p.lower hs

theorem completeN0031 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0029)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0031 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0031,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0031_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0037 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sEQR sFQR
        · exact completeN0036 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0035 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact completeN0034 p hP hQ hs sAQR sBQR sEQR sFQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0033 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact completeN0032 p hP hQ hs sAQR sBQR sEQR sFQR

theorem completeN0029 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0003)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0029 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0029,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0029_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sAPS.le) (show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sAPS.le) (show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sEPS sFPS
        · exact (not_lt_of_ge sAPS.le) (show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))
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
        · exact (not_lt_of_ge sBPS.le) (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sBPS.le) (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact (not_lt_of_ge sBPS.le) (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel))
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeN0031 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0030 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS

theorem completeN0038 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0003)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0038 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0038,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0038_checked
  exact geometryN0038 p hP hQ hs

theorem completeN0039 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0003)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0039 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0039,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0039_checked
  exact geometryN0039 p hP hQ hs

theorem completeN0040 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0003)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0040 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0040,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0040_checked
  exact geometryN0040 p.lower hs

theorem completeN0041 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0003)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0041 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0041,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0041_checked
  exact geometryN0041 p.lower hs

theorem completeN0042 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0003)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0042 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0042,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0042_checked
  exact geometryN0042 p hP hQ hs

theorem completeN0043 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0003)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0043 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0043,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0043_checked
  exact geometryN0043 p.lower hs

theorem completeN0044 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0003)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0044 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0044,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0044_checked
  exact geometryN0044 p.lower hs

theorem completeN0003 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0002)
    (gQRS : OrientHolds true (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0003 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0003,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) true gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0003_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0044 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0043 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact completeN0042 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact completeN0041 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0040 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact completeN0039 p hP hQ hs sAPR sBPR sEPR sFPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0038 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0029 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact completeN0004 p hP hQ hs sAPR sBPR sEPR sFPR

theorem completeN0046 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0045)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0046 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0046,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0046_checked
  exact geometryN0046 p.lower hs

theorem completeN0047 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0045)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0047 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0047,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0047_checked
  exact geometryN0047 p.lower hs

theorem completeN0050 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0049)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0050 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0050,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0050_checked
  exact geometryN0050 p.lower hs

theorem completeN0051 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0049)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0051 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0051,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0051_checked
  exact geometryN0051 p hP hQ hs

theorem completeN0052 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0049)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0052 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0052,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0052_checked
  exact geometryN0052 p hP hQ hs

theorem completeN0049 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0048)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0049 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0049,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0049_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sAPS.le) (show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sAPS.le) (show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sEPS sFPS
        · exact (not_lt_of_ge sAPS.le) (show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))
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
        · exact (not_lt_of_ge sBPS.le) (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sBPS.le) (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact (not_lt_of_ge sBPS.le) (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel))
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeN0052 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0051 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact completeN0050 p hP hQ hs sAPS sBPS sEPS sFPS

theorem completeN0053 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0048)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0053 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0053,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0053_checked
  exact geometryN0053 p hP hQ hs

theorem completeN0054 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0048)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0054 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0054,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0054_checked
  exact geometryN0054 p hP hQ hs

theorem completeN0055 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0048)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0055 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0055,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0055_checked
  exact geometryN0055 p.lower hs

theorem completeN0056 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0048)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0056 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0056,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0056_checked
  exact geometryN0056 p.lower hs

theorem completeN0057 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0048)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0057 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0057,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0057_checked
  exact geometryN0057 p.lower hs

theorem completeN0058 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0048)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0058 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0058,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0058_checked
  exact geometryN0058 p.lower hs

theorem completeN0059 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0048)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0059 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0059,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0059_checked
  exact geometryN0059 p.lower hs

theorem completeN0060 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0048)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0060 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0060,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0060_checked
  exact geometryN0060 p.lower hs

theorem completeN0048 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0045)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0048 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0048,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0048_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0060 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0059 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact completeN0058 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact completeN0057 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0056 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact completeN0055 p hP hQ hs sAPR sBPR sEPR sFPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0054 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0053 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact completeN0049 p hP hQ hs sAPR sBPR sEPR sFPR

theorem completeN0045 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0002)
    (gQRS : OrientHolds false (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0045 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0045,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) false gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0045_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sEQR.le) (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sEQR.le) (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sEQR sFQR
        · exact completeN0048 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact (not_lt_of_ge sEQR.le) (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sEQR.le) (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact completeN0047 p hP hQ hs sAQR sBQR sEQR sFQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sEQR.le) (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sEQR.le) (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact completeN0046 p hP hQ hs sAQR sBQR sEQR sFQR

theorem completeN0002 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0001)
    (gPRS : OrientHolds true (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0002 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0002,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) true gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0002_checked
  rcases lt_or_gt_of_ne (p.noncollinear 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sQRS | sQRS
  · exact completeN0045 p hP hQ hs sQRS
  · exact completeN0003 p hP hQ hs sQRS

theorem completeN0061 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0001)
    (gPRS : OrientHolds false (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0061 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0061,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) false gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0061_checked
  exact geometryN0061 p hP hQ hs

theorem completeN0001 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0000)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0001 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0001,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0001_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPRS | sPRS
  · exact completeN0061 p hP hQ hs sPRS
  · exact completeN0002 p hP hQ hs sPRS

theorem completeN0066 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0065)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0066 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0066,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0066_checked
  exact geometryN0066 p hP hQ hs

theorem completeN0068 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0067)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0068 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0068,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0068_checked
  exact geometryN0068 p hP hQ hs

theorem completeN0069 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0067)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0069 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0069,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0069_checked
  exact geometryN0069 p hP hQ hs

theorem completeN0071 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0070)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0071 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0071,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0071_checked
  exact geometryN0071 p.lower hs

theorem completeN0072 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0070)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0072 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0072,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0072_checked
  exact geometryN0072 p hP hQ hs

theorem completeN0073 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0070)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0073 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0073,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0073_checked
  exact geometryN0073 p.lower hs

theorem completeN0074 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0070)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0074 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0074,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0074_checked
  exact geometryN0074 p hP hQ hs

theorem completeN0075 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0070)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0075 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0075,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0075_checked
  exact geometryN0075 p hP hQ hs

theorem completeN0076 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0070)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0076 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0076,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0076_checked
  exact geometryN0076 p hP hQ hs

theorem completeN0070 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0067)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0070 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0070,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0070_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeN0076 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0075 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact completeN0074 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0073 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeN0072 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0071 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS

theorem completeN0067 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0065)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0067 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0067,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0067_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0070 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0069 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0068 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR

theorem completeN0065 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0064)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0065 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0065,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0065_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sAPS.le) (show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sAPS.le) (show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sEPS sFPS
        · exact (not_lt_of_ge sAPS.le) (show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))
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
        · exact (not_lt_of_ge sBPS.le) (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sBPS.le) (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact (not_lt_of_ge sBPS.le) (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel))
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeN0067 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0066 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS

theorem completeN0078 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0077)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0078 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0078,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0078_checked
  exact geometryN0078 p.lower hs

theorem completeN0079 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0077)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0079 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0079,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0079_checked
  exact geometryN0079 p hP hQ hs

theorem completeN0080 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0077)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0080 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0080,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0080_checked
  exact geometryN0080 p.lower hs

theorem completeN0081 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0077)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0081 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0081,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0081_checked
  exact geometryN0081 p.lower hs

theorem completeN0082 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0077)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0082 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0082,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0082_checked
  exact geometryN0082 p hP hQ hs

theorem completeN0083 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0077)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0083 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0083,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0083_checked
  exact geometryN0083 p.lower hs

theorem completeN0077 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0064)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0077 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0077,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0077_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0083 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0082 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact completeN0081 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0080 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0079 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0078 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR

theorem completeN0084 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0064)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0084 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0084,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0084_checked
  exact geometryN0084 p hP hQ hs

theorem completeN0085 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0064)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0085 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0085,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0085_checked
  exact geometryN0085 p.lower hs

theorem completeN0086 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0064)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0086 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0086,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0086_checked
  exact geometryN0086 p hP hQ hs

theorem completeN0087 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0064)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0087 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0087,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0087_checked
  exact geometryN0087 p.lower hs

theorem completeN0064 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0063)
    (gQRS : OrientHolds true (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0064 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0064,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) true gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0064_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0087 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0086 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact completeN0085 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0084 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0077 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0065 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEPR

theorem completeN0090 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0089)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0090 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0090,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0090_checked
  exact geometryN0090 p hP hQ hs

theorem completeN0092 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0091)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0092 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0092,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0092_checked
  exact geometryN0092 p.lower hs

theorem completeN0093 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0091)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0093 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0093,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0093_checked
  exact geometryN0093 p.lower hs

theorem completeN0094 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0091)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0094 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0094,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0094_checked
  exact geometryN0094 p.lower hs

theorem completeN0095 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0091)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0095 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0095,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0095_checked
  exact geometryN0095 p.lower hs

theorem completeN0096 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0091)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0096 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0096,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0096_checked
  exact geometryN0096 p hP hQ hs

theorem completeN0099 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0098)
    (gAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0099 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0099,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) true gAEP]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0099_checked
  exact geometryN0099 p.lower hs

theorem completeN0101 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0100)
    (gBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0101 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0101,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) true gBEP]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0101_checked
  exact geometryN0101 p.lower hs

theorem completeN0104 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0103)
    (gEHR : OrientHolds true (Bracket.eval W (4,1,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0104 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0104,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (4,1,8) true gEHR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0104_checked
  exact geometryN0104 p hP hQ hs

theorem completeN0105 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0103)
    (gEHR : OrientHolds false (Bracket.eval W (4,1,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0105 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0105,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (4,1,8) false gEHR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0105_checked
  exact geometryN0105 p hP hQ hs

theorem completeN0103 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0102)
    (gAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0103 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0103,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) true gAFQ]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0103_checked
  rcases lt_or_gt_of_ne (p.noncollinear 4 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEHR | sEHR
  · exact completeN0105 p hP hQ hs sEHR
  · exact completeN0104 p hP hQ hs sEHR

theorem completeN0106 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0102)
    (gAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0106 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0106,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) false gAFQ]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0106_checked
  exact geometryN0106 p.lower hs

theorem completeN0102 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0100)
    (gBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0102 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0102,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) false gBEP]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0102_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAFQ | sAFQ
  · exact completeN0106 p hP hQ hs sAFQ
  · exact completeN0103 p hP hQ hs sAFQ

theorem completeN0100 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0098)
    (gAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0100 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0100,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) false gAEP]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0100_checked
  rcases lt_or_gt_of_ne (p.noncollinear 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBEP | sBEP
  · exact completeN0102 p hP hQ hs sBEP
  · exact completeN0101 p hP hQ hs sBEP

theorem completeN0098 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0097)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0098 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0098,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0098_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAEP | sAEP
  · exact completeN0100 p hP hQ hs sAEP
  · exact completeN0099 p hP hQ hs sAEP

theorem completeN0107 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0097)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0107 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0107,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0107_checked
  exact geometryN0107 p hP hQ hs

theorem completeN0097 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0091)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0097 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0097,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0097_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0107 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sEQS sFQS
        · exact completeN0098 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAQS

theorem completeN0091 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0089)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0091 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0091,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0091_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0097 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sEQR sFQR
        · exact completeN0096 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0095 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact completeN0094 p hP hQ hs sAQR sBQR sEQR sFQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0093 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact completeN0092 p hP hQ hs sAQR sBQR sEQR sFQR

theorem completeN0089 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0088)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0089 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0089,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0089_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sAPS.le) (show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sAPS.le) (show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sEPS sFPS
        · exact (not_lt_of_ge sAPS.le) (show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))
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
        · exact (not_lt_of_ge sBPS.le) (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sBPS.le) (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact (not_lt_of_ge sBPS.le) (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel))
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeN0091 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0090 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS

theorem completeN0108 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0088)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0108 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0108,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0108_checked
  exact geometryN0108 p hP hQ hs

theorem completeN0109 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0088)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0109 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0109,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0109_checked
  exact geometryN0109 p.lower hs

theorem completeN0110 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0088)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0110 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0110,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0110_checked
  exact geometryN0110 p.lower hs

theorem completeN0111 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0088)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0111 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0111,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0111_checked
  exact geometryN0111 p.lower hs

theorem completeN0112 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0088)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0112 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0112,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0112_checked
  exact geometryN0112 p.lower hs

theorem completeN0088 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0063)
    (gQRS : OrientHolds false (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0088 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0088,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) false gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0088_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0112 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0111 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact completeN0110 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0109 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0108 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0089 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEPR

theorem completeN0063 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0062)
    (gPRS : OrientHolds true (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0063 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0063,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) true gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0063_checked
  rcases lt_or_gt_of_ne (p.noncollinear 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sQRS | sQRS
  · exact completeN0088 p hP hQ hs sQRS
  · exact completeN0064 p hP hQ hs sQRS

theorem completeN0114 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0113)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0114 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0114,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0114_checked
  exact geometryN0114 p.lower hs

theorem completeN0116 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0115)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0116 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0116,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0116_checked
  exact geometryN0116 p hP hQ hs

theorem completeN0117 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0115)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0117 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0117,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0117_checked
  exact geometryN0117 p hP hQ hs

theorem completeN0118 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0115)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0118 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0118,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0118_checked
  exact geometryN0118 p hP hQ hs

theorem completeN0119 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0115)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0119 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0119,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0119_checked
  exact geometryN0119 p.lower hs

theorem completeN0120 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0115)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0120 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0120,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0120_checked
  exact geometryN0120 p hP hQ hs

theorem completeN0121 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0115)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0121 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0121,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0121_checked
  exact geometryN0121 p.lower hs

theorem completeN0115 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0113)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0115 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0115,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0115_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0121 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sEPS sFPS
        · exact completeN0120 p hP hQ hs sAPS sBPS sEPS sFPS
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
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0119 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact completeN0118 p hP hQ hs sAPS sBPS sEPS sFPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0117 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact completeN0116 p hP hQ hs sAPS sBPS sEPS sFPS

theorem completeN0122 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0113)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0122 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0122,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0122_checked
  exact geometryN0122 p.lower hs

theorem completeN0123 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0113)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0123 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0123,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0123_checked
  exact geometryN0123 p hP hQ hs

theorem completeN0124 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0113)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0124 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0124,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0124_checked
  exact geometryN0124 p hP hQ hs

theorem completeN0125 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0113)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0125 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0125,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0125_checked
  exact geometryN0125 p hP hQ hs

theorem completeN0113 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0062)
    (gPRS : OrientHolds false (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0113 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0113,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) false gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0113_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge sFPR.le) (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0125 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact completeN0124 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact (not_lt_of_ge sFPR.le) (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0123 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact completeN0122 p hP hQ hs sAPR sBPR sEPR sFPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge sFPR.le) (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0115 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact completeN0114 p hP hQ hs sAPR sBPR sEPR sFPR

theorem completeN0062 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0000)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0062 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0062,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0062_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPRS | sPRS
  · exact completeN0113 p hP hQ hs sPRS
  · exact completeN0063 p hP hQ hs sPRS

theorem completeN0128 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0127)
    (gQRS : OrientHolds true (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0128 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0128,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) true gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0128_checked
  exact geometryN0128 p hP hQ hs

theorem completeN0131 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0130)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0131 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0131,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0131_checked
  exact geometryN0131 p.lower hs

theorem completeN0132 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0130)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0132 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0132,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0132_checked
  exact geometryN0132 p.lower hs

theorem completeN0133 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0130)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0133 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0133,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0133_checked
  exact geometryN0133 p.lower hs

theorem completeN0134 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0130)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0134 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0134,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0134_checked
  exact geometryN0134 p.lower hs

theorem completeN0135 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0130)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0135 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0135,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0135_checked
  exact geometryN0135 p.lower hs

theorem completeN0136 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0130)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0136 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0136,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0136_checked
  exact geometryN0136 p.lower hs

theorem completeN0137 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0130)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0137 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0137,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0137_checked
  exact geometryN0137 p hP hQ hs

theorem completeN0138 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0130)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0138 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0138,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0138_checked
  exact geometryN0138 p hP hQ hs

theorem completeN0140 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0139)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0140 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0140,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0140_checked
  exact geometryN0140 p hP hQ hs

theorem completeN0141 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0139)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0141 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0141,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0141_checked
  exact geometryN0141 p hP hQ hs

theorem completeN0142 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0139)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0142 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0142,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0142_checked
  exact geometryN0142 p.lower hs

theorem completeN0139 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0130)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0139 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0139,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0139_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeN0142 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0141 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sEQS sFQS
        · exact completeN0140 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAQS

theorem completeN0130 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0129)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0130 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0130,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0130_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0139 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0138 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sEQR sFQR
        · exact completeN0137 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact completeN0136 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0135 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact completeN0134 p hP hQ hs sAQR sBQR sEQR sFQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0133 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0132 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact completeN0131 p hP hQ hs sAQR sBQR sEQR sFQR

theorem completeN0143 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0129)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0143 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0143,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0143_checked
  exact geometryN0143 p.lower hs

theorem completeN0144 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0129)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0144 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0144,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0144_checked
  exact geometryN0144 p.lower hs

theorem completeN0129 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0127)
    (gQRS : OrientHolds false (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0129 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0129,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) false gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0129_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0144 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sFPR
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
        · exact completeN0143 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0130 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEPR

theorem completeN0127 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0126)
    (gPRS : OrientHolds true (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0127 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0127,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) true gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0127_checked
  rcases lt_or_gt_of_ne (p.noncollinear 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sQRS | sQRS
  · exact completeN0129 p hP hQ hs sQRS
  · exact completeN0128 p hP hQ hs sQRS

theorem completeN0146 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0145)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0146 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0146,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0146_checked
  exact geometryN0146 p.lower hs

theorem completeN0147 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0145)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0147 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0147,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0147_checked
  exact geometryN0147 p.lower hs

theorem completeN0149 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0148)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0149 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0149,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0149_checked
  exact geometryN0149 p hP hQ hs

theorem completeN0150 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0148)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0150 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0150,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0150_checked
  exact geometryN0150 p hP hQ hs

theorem completeN0151 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0148)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0151 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0151,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0151_checked
  exact geometryN0151 p hP hQ hs

theorem completeN0152 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0148)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0152 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0152,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0152_checked
  exact geometryN0152 p hP hQ hs

theorem completeN0153 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0148)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0153 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0153,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0153_checked
  exact geometryN0153 p hP hQ hs

theorem completeN0154 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0148)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0154 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0154,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0154_checked
  exact geometryN0154 p.lower hs

theorem completeN0155 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0148)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0155 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0155,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0155_checked
  exact geometryN0155 p hP hQ hs

theorem completeN0156 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0148)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0156 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0156,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0156_checked
  exact geometryN0156 p hP hQ hs

theorem completeN0157 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0148)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0157 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0157,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0157_checked
  exact geometryN0157 p.lower hs

theorem completeN0148 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0145)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0148 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0148,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0148_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeN0157 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0156 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sEPS sFPS
        · exact completeN0155 p hP hQ hs sAPS sBPS sEPS sFPS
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
        · exact completeN0154 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0153 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact completeN0152 p hP hQ hs sAPS sBPS sEPS sFPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeN0151 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0150 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact completeN0149 p hP hQ hs sAPS sBPS sEPS sFPS

theorem completeN0158 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0145)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0158 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0158,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0158_checked
  exact geometryN0158 p.lower hs

theorem completeN0159 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0145)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0159 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0159,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0159_checked
  exact geometryN0159 p.lower hs

theorem completeN0160 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0145)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0160 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0160,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0160_checked
  exact geometryN0160 p.lower hs

theorem completeN0161 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0145)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0161 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0161,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0161_checked
  exact geometryN0161 p hP hQ hs

theorem completeN0162 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0145)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0162 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0162,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0162_checked
  exact geometryN0162 p hP hQ hs

theorem completeN0163 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0145)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0163 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0163,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0163_checked
  exact geometryN0163 p.lower hs

theorem completeN0145 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0126)
    (gPRS : OrientHolds false (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0145 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0145,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) false gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0145_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0163 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0162 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact completeN0161 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact completeN0160 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0159 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact completeN0158 p hP hQ hs sAPR sBPR sEPR sFPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0148 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0147 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact completeN0146 p hP hQ hs sAPR sBPR sEPR sFPR

theorem completeN0126 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0000)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0126 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0126,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0126_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPRS | sPRS
  · exact completeN0145 p hP hQ hs sPRS
  · exact completeN0127 p hP hQ hs sPRS

theorem completeN0165 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0164)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0165 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0165,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0165_checked
  exact geometryN0165 p.lower hs

theorem completeN0168 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0167)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0168 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0168,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0168_checked
  exact geometryN0168 p.lower hs

theorem completeN0169 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0167)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0169 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0169,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0169_checked
  exact geometryN0169 p.lower hs

theorem completeN0171 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0170)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0171 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0171,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0171_checked
  exact geometryN0171 p.lower hs

theorem completeN0172 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0170)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0172 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0172,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0172_checked
  exact geometryN0172 p hP hQ hs

theorem completeN0173 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0170)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0173 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0173,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0173_checked
  exact geometryN0173 p.lower hs

theorem completeN0174 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0170)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0174 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0174,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0174_checked
  exact geometryN0174 p hP hQ hs

theorem completeN0175 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0170)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0175 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0175,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0175_checked
  exact geometryN0175 p hP hQ hs

theorem completeN0176 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0170)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0176 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0176,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0176_checked
  exact geometryN0176 p hP hQ hs

theorem completeN0170 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0167)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0170 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0170,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0170_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0176 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sEQR sFQR
        · exact completeN0175 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0174 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact completeN0173 p hP hQ hs sAQR sBQR sEQR sFQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0172 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact completeN0171 p hP hQ hs sAQR sBQR sEQR sFQR

theorem completeN0167 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0166)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0167 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0167,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0167_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sEQS.le) (show OrientHolds true (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sEQS.le) (show OrientHolds true (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sEQS sFQS
        · exact completeN0170 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact (not_lt_of_ge sEQS.le) (show OrientHolds true (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sEQS.le) (show OrientHolds true (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact completeN0169 p hP hQ hs sAQS sBQS sEQS sFQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sEQS.le) (show OrientHolds true (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sEQS.le) (show OrientHolds true (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact completeN0168 p hP hQ hs sAQS sBQS sEQS sFQS

theorem completeN0177 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0166)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0177 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0177,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0177_checked
  exact geometryN0177 p hP hQ hs

theorem completeN0178 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0166)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0178 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0178,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0178_checked
  exact geometryN0178 p hP hQ hs

theorem completeN0179 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0166)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0179 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0179,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0179_checked
  exact geometryN0179 p.lower hs

theorem completeN0180 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0166)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0180 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0180,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0180_checked
  exact geometryN0180 p hP hQ hs

theorem completeN0181 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0166)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0181 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0181,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0181_checked
  exact geometryN0181 p.lower hs

theorem completeN0166 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0164)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0166 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0166,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0166_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0181 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sEPS sFPS
        · exact completeN0180 p hP hQ hs sAPS sBPS sEPS sFPS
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
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0179 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact completeN0178 p hP hQ hs sAPS sBPS sEPS sFPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0177 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact completeN0167 p hP hQ hs sAPS sBPS sEPS sFPS

theorem completeN0182 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0164)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0182 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0182,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0182_checked
  exact geometryN0182 p.lower hs

theorem completeN0183 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0164)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0183 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0183,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0183_checked
  exact geometryN0183 p hP hQ hs

theorem completeN0184 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0164)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0184 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0184,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0184_checked
  exact geometryN0184 p hP hQ hs

theorem completeN0185 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0164)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0185 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0185,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0185_checked
  exact geometryN0185 p hP hQ hs

theorem completeN0164 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0000)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0164 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0164,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0164_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge sFPR.le) (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0185 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact completeN0184 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact (not_lt_of_ge sFPR.le) (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0183 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact completeN0182 p hP hQ hs sAPR sBPR sEPR sFPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge sFPR.le) (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0166 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact completeN0165 p hP hQ hs sAPR sBPR sEPR sFPR

theorem completeN0187 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0186)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0187 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0187,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0187_checked
  exact geometryN0187 p.lower hs

theorem completeN0189 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0188)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0189 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0189,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0189_checked
  exact geometryN0189 p hP hQ hs

theorem completeN0190 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0188)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0190 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0190,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0190_checked
  exact geometryN0190 p hP hQ hs

theorem completeN0191 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0188)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0191 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0191,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0191_checked
  exact geometryN0191 p hP hQ hs

theorem completeN0192 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0188)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0192 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0192,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0192_checked
  exact geometryN0192 p.lower hs

theorem completeN0193 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0188)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0193 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0193,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0193_checked
  exact geometryN0193 p hP hQ hs

theorem completeN0194 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0188)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0194 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0194,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0194_checked
  exact geometryN0194 p.lower hs

theorem completeN0188 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0186)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0188 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0188,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0188_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0194 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sEPS sFPS
        · exact completeN0193 p hP hQ hs sAPS sBPS sEPS sFPS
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
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0192 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact completeN0191 p hP hQ hs sAPS sBPS sEPS sFPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0190 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact completeN0189 p hP hQ hs sAPS sBPS sEPS sFPS

theorem completeN0197 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0196)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0197 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0197,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0197_checked
  exact geometryN0197 p.lower hs

theorem completeN0198 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0196)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0198 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0198,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0198_checked
  exact geometryN0198 p.lower hs

theorem completeN0200 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0199)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0200 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0200,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0200_checked
  exact geometryN0200 p.lower hs

theorem completeN0201 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0199)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0201 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0201,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0201_checked
  exact geometryN0201 p.lower hs

theorem completeN0202 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0199)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0202 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0202,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0202_checked
  exact geometryN0202 p hP hQ hs

theorem completeN0203 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0199)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0203 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0203,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0203_checked
  exact geometryN0203 p.lower hs

theorem completeN0204 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0199)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0204 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0204,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0204_checked
  exact geometryN0204 p.lower hs

theorem completeN0205 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0199)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0205 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0205,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0205_checked
  exact geometryN0205 p hP hQ hs

theorem completeN0209 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0208)
    (gAER : OrientHolds true (Bracket.eval W (0,4,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0209 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0209,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,8) true gAER]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0209_checked
  exact geometryN0209 p hP hQ hs

theorem completeN0210 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0208)
    (gAER : OrientHolds false (Bracket.eval W (0,4,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0210 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0210,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,8) false gAER]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0210_checked
  exact geometryN0210 p hP hQ hs

theorem completeN0208 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0207)
    (gAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0208 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0208,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) true gAFQ]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0208_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAER | sAER
  · exact completeN0210 p hP hQ hs sAER
  · exact completeN0209 p hP hQ hs sAER

theorem completeN0211 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0207)
    (gAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0211 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0211,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) false gAFQ]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0211_checked
  exact geometryN0211 p.lower hs

theorem completeN0207 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0206)
    (gAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0207 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0207,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,7) true gAEQ]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0207_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAFQ | sAFQ
  · exact completeN0211 p hP hQ hs sAFQ
  · exact completeN0208 p hP hQ hs sAFQ

theorem completeN0212 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0206)
    (gAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0212 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0212,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,7) false gAEQ]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0212_checked
  exact geometryN0212 p.lower hs

theorem completeN0206 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0199)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0206 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0206,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0206_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAEQ | sAEQ
  · exact completeN0212 p hP hQ hs sAEQ
  · exact completeN0207 p hP hQ hs sAEQ

theorem completeN0213 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0199)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0213 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0213,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0213_checked
  exact geometryN0213 p hP hQ hs

theorem completeN0215 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0214)
    (gEHR : OrientHolds true (Bracket.eval W (4,1,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0215 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0215,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (4,1,8) true gEHR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0215_checked
  exact geometryN0215 p hP hQ hs

theorem completeN0216 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0214)
    (gEHR : OrientHolds false (Bracket.eval W (4,1,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0216 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0216,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (4,1,8) false gEHR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0216_checked
  exact geometryN0216 p hP hQ hs

theorem completeN0214 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0199)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0214 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0214,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0214_checked
  rcases lt_or_gt_of_ne (p.noncollinear 4 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEHR | sEHR
  · exact completeN0216 p hP hQ hs sEHR
  · exact completeN0215 p hP hQ hs sEHR

theorem completeN0199 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0196)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0199 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0199,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0199_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0214 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0213 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sEQR sFQR
        · exact completeN0206 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact completeN0205 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0204 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact completeN0203 p hP hQ hs sAQR sBQR sEQR sFQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0202 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0201 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact completeN0200 p hP hQ hs sAQR sBQR sEQR sFQR

theorem completeN0196 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0195)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0196 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0196,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0196_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sEQS.le) (show OrientHolds true (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sEQS.le) (show OrientHolds true (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sEQS sFQS
        · exact completeN0199 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact (not_lt_of_ge sEQS.le) (show OrientHolds true (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sEQS.le) (show OrientHolds true (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact completeN0198 p hP hQ hs sAQS sBQS sEQS sFQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sEQS.le) (show OrientHolds true (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sEQS.le) (show OrientHolds true (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact completeN0197 p hP hQ hs sAQS sBQS sEQS sFQS

theorem completeN0218 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0217)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0218 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0218,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0218_checked
  exact geometryN0218 p.lower hs

theorem completeN0219 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0217)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0219 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0219,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0219_checked
  exact geometryN0219 p hP hQ hs

theorem completeN0220 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0217)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0220 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0220,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0220_checked
  exact geometryN0220 p.lower hs

theorem completeN0221 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0217)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0221 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0221,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0221_checked
  exact geometryN0221 p hP hQ hs

theorem completeN0223 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0222)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0223 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0223,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0223_checked
  exact geometryN0223 p.lower hs

theorem completeN0224 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0222)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0224 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0224,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0224_checked
  exact geometryN0224 p.lower hs

theorem completeN0225 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0222)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0225 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0225,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0225_checked
  exact geometryN0225 p hP hQ hs

theorem completeN0226 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0222)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0226 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0226,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0226_checked
  exact geometryN0226 p.lower hs

theorem completeN0227 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0222)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0227 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0227,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0227_checked
  exact geometryN0227 p.lower hs

theorem completeN0228 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0222)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0228 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0228,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0228_checked
  exact geometryN0228 p hP hQ hs

theorem completeN0229 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0222)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0229 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0229,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0229_checked
  exact geometryN0229 p hP hQ hs

theorem completeN0231 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0230)
    (gAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0231 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0231,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) true gAEP]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0231_checked
  exact geometryN0231 p.lower hs

theorem completeN0233 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0232)
    (gBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0233 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0233,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) true gBEP]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0233_checked
  exact geometryN0233 p.lower hs

theorem completeN0236 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0235)
    (gAFR : OrientHolds true (Bracket.eval W (0,5,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0236 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0236,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,8) true gAFR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0236_checked
  exact geometryN0236 p hP hQ hs

theorem completeN0238 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0237)
    (gBFR : OrientHolds true (Bracket.eval W (2,5,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0238 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0238,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,5,8) true gBFR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0238_checked
  exact geometryN0238 p hP hQ hs

theorem completeN0239 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0237)
    (gBFR : OrientHolds false (Bracket.eval W (2,5,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0239 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0239,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,5,8) false gBFR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0239_checked
  exact geometryN0239 p hP hQ hs

theorem completeN0237 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0235)
    (gAFR : OrientHolds false (Bracket.eval W (0,5,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0237 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0237,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,8) false gAFR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0237_checked
  rcases lt_or_gt_of_ne (p.noncollinear 2 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBFR | sBFR
  · exact completeN0239 p hP hQ hs sBFR
  · exact completeN0238 p hP hQ hs sBFR

theorem completeN0235 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0234)
    (gAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0235 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0235,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) true gAFQ]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0235_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAFR | sAFR
  · exact completeN0237 p hP hQ hs sAFR
  · exact completeN0236 p hP hQ hs sAFR

theorem completeN0240 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0234)
    (gAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0240 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0240,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) false gAFQ]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0240_checked
  exact geometryN0240 p.lower hs

theorem completeN0234 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0232)
    (gBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0234 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0234,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) false gBEP]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0234_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAFQ | sAFQ
  · exact completeN0240 p hP hQ hs sAFQ
  · exact completeN0235 p hP hQ hs sAFQ

theorem completeN0232 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0230)
    (gAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0232 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0232,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) false gAEP]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0232_checked
  rcases lt_or_gt_of_ne (p.noncollinear 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBEP | sBEP
  · exact completeN0234 p hP hQ hs sBEP
  · exact completeN0233 p hP hQ hs sBEP

theorem completeN0230 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0222)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0230 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0230,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0230_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAEP | sAEP
  · exact completeN0232 p hP hQ hs sAEP
  · exact completeN0231 p hP hQ hs sAEP

theorem completeN0241 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0222)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0241 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0241,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0241_checked
  exact geometryN0241 p hP hQ hs

theorem completeN0222 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0217)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0222 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0222,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0222_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0241 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0230 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sEQR sFQR
        · exact completeN0229 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact completeN0228 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0227 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact completeN0226 p hP hQ hs sAQR sBQR sEQR sFQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0225 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0224 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact completeN0223 p hP hQ hs sAQR sBQR sEQR sFQR

theorem completeN0243 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0242)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0243 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0243,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0243_checked
  exact geometryN0243 p.lower hs

theorem completeN0244 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0242)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0244 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0244,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0244_checked
  exact geometryN0244 p hP hQ hs

theorem completeN0245 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0242)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0245 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0245,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0245_checked
  exact geometryN0245 p.lower hs

theorem completeN0246 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0242)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0246 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0246,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0246_checked
  exact geometryN0246 p hP hQ hs

theorem completeN0247 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0242)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0247 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0247,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0247_checked
  exact geometryN0247 p hP hQ hs

theorem completeN0248 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0242)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0248 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0248,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0248_checked
  exact geometryN0248 p hP hQ hs

theorem completeN0242 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0217)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0242 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0242,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0242_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0248 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0247 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact completeN0246 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0245 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0244 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0243 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR

theorem completeN0217 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0195)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0217 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0217,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0217_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0242 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sEQS sFQS
        · exact completeN0222 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0221 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact completeN0220 p hP hQ hs sAQS sBQS sEQS sFQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0219 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact completeN0218 p hP hQ hs sAQS sBQS sEQS sFQS

theorem completeN0250 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0249)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0250 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0250,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0250_checked
  exact geometryN0250 p.lower hs

theorem completeN0251 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0249)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0251 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0251,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0251_checked
  exact geometryN0251 p.lower hs

theorem completeN0252 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0249)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0252 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0252,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0252_checked
  exact geometryN0252 p hP hQ hs

theorem completeN0253 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0249)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0253 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0253,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0253_checked
  exact geometryN0253 p.lower hs

theorem completeN0254 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0249)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0254 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0254,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0254_checked
  exact geometryN0254 p.lower hs

theorem completeN0255 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0249)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0255 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0255,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0255_checked
  exact geometryN0255 p hP hQ hs

theorem completeN0256 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0249)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0256 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0256,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0256_checked
  exact geometryN0256 p hP hQ hs

theorem completeN0257 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0249)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0257 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0257,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0257_checked
  exact geometryN0257 p hP hQ hs

theorem completeN0260 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0259)
    (gAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0260 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0260,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) true gAEP]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0260_checked
  exact geometryN0260 p.lower hs

theorem completeN0262 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0261)
    (gBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0262 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0262,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) true gBEP]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0262_checked
  exact geometryN0262 p.lower hs

theorem completeN0264 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0263)
    (gEHR : OrientHolds true (Bracket.eval W (4,1,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0264 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0264,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (4,1,8) true gEHR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0264_checked
  exact geometryN0264 p hP hQ hs

theorem completeN0265 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0263)
    (gEHR : OrientHolds false (Bracket.eval W (4,1,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0265 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0265,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (4,1,8) false gEHR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0265_checked
  exact geometryN0265 p hP hQ hs

theorem completeN0263 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0261)
    (gBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0263 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0263,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) false gBEP]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0263_checked
  rcases lt_or_gt_of_ne (p.noncollinear 4 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEHR | sEHR
  · exact completeN0265 p hP hQ hs sEHR
  · exact completeN0264 p hP hQ hs sEHR

theorem completeN0261 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0259)
    (gAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0261 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0261,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) false gAEP]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0261_checked
  rcases lt_or_gt_of_ne (p.noncollinear 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBEP | sBEP
  · exact completeN0263 p hP hQ hs sBEP
  · exact completeN0262 p hP hQ hs sBEP

theorem completeN0259 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0258)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0259 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0259,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0259_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAEP | sAEP
  · exact completeN0261 p hP hQ hs sAEP
  · exact completeN0260 p hP hQ hs sAEP

theorem completeN0266 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0258)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0266 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0266,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0266_checked
  exact geometryN0266 p hP hQ hs

theorem completeN0267 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0258)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0267 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0267,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0267_checked
  exact geometryN0267 p.lower hs

theorem completeN0258 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0249)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0258 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0258,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0258_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeN0267 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact completeN0266 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sEQS sFQS
        · exact completeN0259 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sAQS

theorem completeN0249 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0195)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0249 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0249,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0249_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0258 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0257 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sEQR sFQR
        · exact completeN0256 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact completeN0255 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0254 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact completeN0253 p hP hQ hs sAQR sBQR sEQR sFQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeN0252 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeN0251 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact completeN0250 p hP hQ hs sAQR sBQR sEQR sFQR

theorem completeN0268 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0195)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0268 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0268,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0268_checked
  exact geometryN0268 p hP hQ hs

theorem completeN0269 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0195)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0269 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0269,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0269_checked
  exact geometryN0269 p hP hQ hs

theorem completeN0270 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0195)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0270 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0270,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0270_checked
  exact geometryN0270 p.lower hs

theorem completeN0271 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0195)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0271 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0271,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0271_checked
  exact geometryN0271 p hP hQ hs

theorem completeN0272 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0195)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0272 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0272,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0272_checked
  exact geometryN0272 p hP hQ hs

theorem completeN0273 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0195)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0273 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0273,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0273_checked
  exact geometryN0273 p.lower hs

theorem completeN0195 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0186)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0195 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0195,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0195_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeN0273 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0272 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sEPS sFPS
        · exact completeN0271 p hP hQ hs sAPS sBPS sEPS sFPS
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
        · exact completeN0270 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0269 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact completeN0268 p hP hQ hs sAPS sBPS sEPS sFPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeN0249 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0217 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact completeN0196 p hP hQ hs sAPS sBPS sEPS sFPS

theorem completeN0274 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0186)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0274 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0274,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0274_checked
  exact geometryN0274 p.lower hs

theorem completeN0275 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0186)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0275 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0275,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0275_checked
  exact geometryN0275 p hP hQ hs

theorem completeN0276 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0186)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0276 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0276,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0276_checked
  exact geometryN0276 p.lower hs

theorem completeN0277 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0186)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0277 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0277,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0277_checked
  exact geometryN0277 p hP hQ hs

theorem completeN0278 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0186)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0278 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0278,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0278_checked
  exact geometryN0278 p hP hQ hs

theorem completeN0279 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0186)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0279 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0279,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0279_checked
  exact geometryN0279 p.lower hs

theorem completeN0186 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0000)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0186 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0186,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0186_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0279 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0278 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact completeN0277 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact completeN0276 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0275 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact completeN0274 p hP hQ hs sAPR sBPR sEPR sFPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0195 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0188 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact completeN0187 p hP hQ hs sAPR sBPR sEPR sFPR

theorem completeN0281 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0280)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0281 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0281,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0281_checked
  exact geometryN0281 p hP hQ hs

theorem completeN0283 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0282)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0283 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0283,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0283_checked
  exact geometryN0283 p hP hQ hs

theorem completeN0284 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0282)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0284 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0284,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0284_checked
  exact geometryN0284 p hP hQ hs

theorem completeN0285 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0282)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0285 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0285,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0285_checked
  exact geometryN0285 p hP hQ hs

theorem completeN0286 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0282)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0286 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0286,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0286_checked
  exact geometryN0286 p.lower hs

theorem completeN0287 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0282)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0287 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0287,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0287_checked
  exact geometryN0287 p hP hQ hs

theorem completeN0288 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0282)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0288 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0288,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0288_checked
  exact geometryN0288 p.lower hs

theorem completeN0282 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0280)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0282 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0282,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0282_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeN0288 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0287 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS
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
        · exact completeN0286 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0285 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeN0284 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0283 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS

theorem completeN0289 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0280)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0289 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0289,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0289_checked
  exact geometryN0289 p hP hQ hs

theorem completeN0290 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0280)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0290 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0290,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0290_checked
  exact geometryN0290 p.lower hs

theorem completeN0291 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0280)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0291 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0291,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0291_checked
  exact geometryN0291 p hP hQ hs

theorem completeN0292 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0280)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0292 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0292,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0292_checked
  exact geometryN0292 p.lower hs

theorem completeN0280 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0000)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0280 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0280,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0280_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0292 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0291 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact completeN0290 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0289 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0282 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0281 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEPR

theorem completeN0000 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    (sHRS : OrientHolds false (Bracket.eval W (1,8,9))) : False := by
  have hall : AllHold (SFact.Holds W) initialN0000 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0000,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0000_checked
  rcases lt_or_gt_of_ne (p.noncollinear 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCRS | sCRS
  · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
    · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
      · exact p.not_upper_uniform false sHRS sCRS sERS sFRS
      · exact completeN0280 p hP hQ hs sHRS sCRS sERS sFRS
    · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
      · exact completeN0164 p hP hQ hs sHRS sCRS sERS sFRS
      · exact completeN0186 p hP hQ hs sHRS sCRS sERS sFRS
  · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
    · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
      · exact completeN0001 p hP hQ hs sHRS sCRS sERS sFRS
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
          false sHRS sCRS sERS sFRS
    · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
      · exact completeN0062 p hP hQ hs sHRS sCRS sERS sFRS
      · exact completeN0126 p hP hQ hs sHRS sCRS sERS sFRS

end

end Heilbronn.Ten.SixBoundary.ExactHull
