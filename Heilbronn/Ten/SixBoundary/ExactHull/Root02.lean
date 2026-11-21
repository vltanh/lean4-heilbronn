module

public import Heilbronn.Ten.SixBoundary.ExactHull.Setting
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometricLeaves05
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometricLeaves06
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows19
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows20
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows21
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows22
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows23
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows24
public import Heilbronn.Ten.SixBoundary.ExactHull.GeometryRows25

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

theorem completeN0296 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0295)
    (gPQS : OrientHolds true (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0296 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0296,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) true gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0296_checked
  exact geometryN0296 p.lower hs

theorem completeN0297 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0295)
    (gPQS : OrientHolds false (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0297 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0297,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) false gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0297_checked
  exact geometryN0297 p.lower hs

theorem completeN0295 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0294)
    (gPQR : OrientHolds true (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0295 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0295,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) true gPQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0295_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQS | sPQS
  · exact completeN0297 p hP hQ hs sPQS
  · exact completeN0296 p hP hQ hs sPQS

theorem completeN0299 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0298)
    (gPQS : OrientHolds true (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0299 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0299,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) true gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0299_checked
  exact geometryN0299 p.lower hs

theorem completeN0303 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0302)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0303 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0303,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0303_checked
  exact geometryN0303 p hP hQ hs

theorem completeN0304 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0302)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0304 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0304,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0304_checked
  exact geometryN0304 p hP hQ hs

theorem completeN0305 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0302)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0305 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0305,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0305_checked
  exact geometryN0305 p hP hQ hs

theorem completeN0306 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0302)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0306 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0306,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0306_checked
  exact geometryN0306 p hP hQ hs

theorem completeN0307 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0302)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0307 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0307,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0307_checked
  exact geometryN0307 p.lower hs

theorem completeN0308 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0302)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0308 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0308,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0308_checked
  exact geometryN0308 p.lower hs

theorem completeN0309 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0302)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0309 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0309,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0309_checked
  exact geometryN0309 p hP hQ hs

theorem completeN0310 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0302)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0310 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0310,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0310_checked
  exact geometryN0310 p.lower hs

theorem completeN0311 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0302)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0311 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0311,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0311_checked
  exact geometryN0311 p.lower hs

theorem completeN0302 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0301)
    (gQRS : OrientHolds true (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0302 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0302,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) true gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0302_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0311 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0310 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact completeN0309 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact completeN0308 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0307 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact completeN0306 p hP hQ hs sAPR sBPR sEPR sFPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0305 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0304 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact completeN0303 p hP hQ hs sAPR sBPR sEPR sFPR

theorem completeN0312 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0301)
    (gQRS : OrientHolds false (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0312 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0312,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) false gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0312_checked
  exact geometryN0312 p.lower hs

theorem completeN0301 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0300)
    (gPRS : OrientHolds true (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0301 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0301,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) true gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0301_checked
  rcases lt_or_gt_of_ne (p.noncollinear 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sQRS | sQRS
  · exact completeN0312 p hP hQ hs sQRS
  · exact completeN0302 p hP hQ hs sQRS

theorem completeN0313 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0300)
    (gPRS : OrientHolds false (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0313 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0313,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) false gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0313_checked
  exact geometryN0313 p.lower hs

theorem completeN0300 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0298)
    (gPQS : OrientHolds false (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0300 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0300,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) false gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0300_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPRS | sPRS
  · exact completeN0313 p hP hQ hs sPRS
  · exact completeN0301 p hP hQ hs sPRS

theorem completeN0298 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0294)
    (gPQR : OrientHolds false (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0298 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0298,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) false gPQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0298_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQS | sPQS
  · exact completeN0300 p hP hQ hs sPQS
  · exact completeN0299 p hP hQ hs sPQS

theorem completeN0294 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0293)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0294 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0294,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0294_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQR | sPQR
  · exact completeN0298 p hP hQ hs sPQR
  · exact completeN0295 p hP hQ hs sPQR

theorem completeN0315 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0314)
    (gPQR : OrientHolds true (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0315 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0315,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) true gPQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0315_checked
  exact geometryN0315 p.lower hs

theorem completeN0317 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0316)
    (gPQS : OrientHolds true (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0317 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0317,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) true gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0317_checked
  exact geometryN0317 p hP hQ hs

theorem completeN0322 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0321)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0322 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0322,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0322_checked
  exact geometryN0322 p hP hQ hs

theorem completeN0324 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0323)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0324 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0324,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0324_checked
  exact geometryN0324 p hP hQ hs

theorem completeN0325 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0323)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0325 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0325,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0325_checked
  exact geometryN0325 p hP hQ hs

theorem completeN0326 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0323)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0326 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0326,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0326_checked
  exact geometryN0326 p hP hQ hs

theorem completeN0323 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0321)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0323 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0323,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0323_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0326 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact completeN0325 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0324 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR

theorem completeN0321 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0320)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0321 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0321,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0321_checked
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
        · exact completeN0323 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0322 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS

theorem completeN0327 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0320)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0327 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0327,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0327_checked
  exact geometryN0327 p hP hQ hs

theorem completeN0328 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0320)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0328 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0328,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0328_checked
  exact geometryN0328 p hP hQ hs

theorem completeN0329 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0320)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0329 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0329,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0329_checked
  exact geometryN0329 p.lower hs

theorem completeN0330 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0320)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0330 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0330,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0330_checked
  exact geometryN0330 p hP hQ hs

theorem completeN0331 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0320)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0331 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0331,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0331_checked
  exact geometryN0331 p.lower hs

theorem completeN0320 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0319)
    (gQRS : OrientHolds true (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0320 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0320,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) true gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0320_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0331 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0330 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact completeN0329 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0328 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0327 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0321 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEPR

theorem completeN0332 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0319)
    (gQRS : OrientHolds false (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0332 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0332,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) false gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0332_checked
  exact geometryN0332 p hP hQ hs

theorem completeN0319 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0318)
    (gPRS : OrientHolds true (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0319 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0319,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) true gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0319_checked
  rcases lt_or_gt_of_ne (p.noncollinear 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sQRS | sQRS
  · exact completeN0332 p hP hQ hs sQRS
  · exact completeN0320 p hP hQ hs sQRS

theorem completeN0333 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0318)
    (gPRS : OrientHolds false (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0333 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0333,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) false gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0333_checked
  exact geometryN0333 p hP hQ hs

theorem completeN0318 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0316)
    (gPQS : OrientHolds false (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0318 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0318,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) false gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0318_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPRS | sPRS
  · exact completeN0333 p hP hQ hs sPRS
  · exact completeN0319 p hP hQ hs sPRS

theorem completeN0316 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0314)
    (gPQR : OrientHolds false (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0316 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0316,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) false gPQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0316_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQS | sPQS
  · exact completeN0318 p hP hQ hs sPQS
  · exact completeN0317 p hP hQ hs sPQS

theorem completeN0314 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0293)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0314 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0314,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0314_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQR | sPQR
  · exact completeN0316 p hP hQ hs sPQR
  · exact completeN0315 p hP hQ hs sPQR

theorem completeN0335 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0334)
    (gPQR : OrientHolds true (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0335 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0335,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) true gPQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0335_checked
  exact geometryN0335 p.lower hs

theorem completeN0337 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0336)
    (gPQS : OrientHolds true (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0337 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0337,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) true gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0337_checked
  exact geometryN0337 p hP hQ hs

theorem completeN0340 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0339)
    (gQRS : OrientHolds true (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0340 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0340,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) true gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0340_checked
  exact geometryN0340 p hP hQ hs

theorem completeN0341 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0339)
    (gQRS : OrientHolds false (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0341 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0341,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) false gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0341_checked
  exact geometryN0341 p hP hQ hs

theorem completeN0339 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0338)
    (gPRS : OrientHolds true (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0339 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0339,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) true gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0339_checked
  rcases lt_or_gt_of_ne (p.noncollinear 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sQRS | sQRS
  · exact completeN0341 p hP hQ hs sQRS
  · exact completeN0340 p hP hQ hs sQRS

theorem completeN0342 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0338)
    (gPRS : OrientHolds false (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0342 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0342,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) false gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0342_checked
  exact geometryN0342 p hP hQ hs

theorem completeN0338 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0336)
    (gPQS : OrientHolds false (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0338 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0338,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) false gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0338_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPRS | sPRS
  · exact completeN0342 p hP hQ hs sPRS
  · exact completeN0339 p hP hQ hs sPRS

theorem completeN0336 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0334)
    (gPQR : OrientHolds false (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0336 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0336,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) false gPQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0336_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQS | sPQS
  · exact completeN0338 p hP hQ hs sPQS
  · exact completeN0337 p hP hQ hs sPQS

theorem completeN0334 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0293)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0334 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0334,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0334_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQR | sPQR
  · exact completeN0336 p hP hQ hs sPQR
  · exact completeN0335 p hP hQ hs sPQR

theorem completeN0343 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0293)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0343 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0343,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0343_checked
  exact geometryN0343 p hP hQ hs

theorem completeN0345 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0344)
    (gPQR : OrientHolds true (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0345 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0345,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) true gPQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0345_checked
  exact geometryN0345 p.lower hs

theorem completeN0347 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0346)
    (gPQS : OrientHolds true (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0347 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0347,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) true gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0347_checked
  exact geometryN0347 p hP hQ hs

theorem completeN0349 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0348)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0349 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0349,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0349_checked
  exact geometryN0349 p.lower hs

theorem completeN0350 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0348)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0350 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0350,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0350_checked
  exact geometryN0350 p hP hQ hs

theorem completeN0352 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0351)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0352 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0352,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0352_checked
  exact geometryN0352 p hP hQ hs

theorem completeN0354 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0353)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0354 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0354,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0354_checked
  exact geometryN0354 p.lower hs

theorem completeN0355 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0353)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0355 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0355,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0355_checked
  exact geometryN0355 p hP hQ hs

theorem completeN0356 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0353)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0356 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0356,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0356_checked
  exact geometryN0356 p.lower hs

theorem completeN0357 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0353)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0357 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0357,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0357_checked
  exact geometryN0357 p hP hQ hs

theorem completeN0358 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0353)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0358 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0358,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) true gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0358_checked
  exact geometryN0358 p hP hQ hs

theorem completeN0359 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0353)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0359 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0359,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0359_checked
  exact geometryN0359 p hP hQ hs

theorem completeN0353 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0351)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0353 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0353,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0353_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0359 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sEQS sFQS
        · exact completeN0358 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact completeN0357 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact completeN0356 p hP hQ hs sAQS sBQS sEQS sFQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeN0355 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact completeN0354 p hP hQ hs sAQS sBQS sEQS sFQS

theorem completeN0360 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0351)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0360 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0360,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0360_checked
  exact geometryN0360 p hP hQ hs

theorem completeN0361 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0351)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0361 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0361,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0361_checked
  exact geometryN0361 p hP hQ hs

theorem completeN0362 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0351)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0362 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0362,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0362_checked
  exact geometryN0362 p hP hQ hs

theorem completeN0363 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0351)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0363 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0363,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0363_checked
  exact geometryN0363 p.lower hs

theorem completeN0364 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0351)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds true (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0364 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0364,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) true gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0364_checked
  exact geometryN0364 p hP hQ hs

theorem completeN0365 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0351)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0365 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0365,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0365_checked
  exact geometryN0365 p hP hQ hs

theorem completeN0366 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0351)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0366 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0366,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0366_checked
  exact geometryN0366 p.lower hs

theorem completeN0351 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0348)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0351 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0351,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0351_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeN0366 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0365 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sAPS sEPS sFPS
        · exact completeN0364 p hP hQ hs sAPS sBPS sEPS sFPS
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
        · exact completeN0363 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0362 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact completeN0361 p hP hQ hs sAPS sBPS sEPS sFPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeN0360 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact completeN0353 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact completeN0352 p hP hQ hs sAPS sBPS sEPS sFPS

theorem completeN0367 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0348)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0367 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0367,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0367_checked
  exact geometryN0367 p.lower hs

theorem completeN0368 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0348)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0368 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0368,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0368_checked
  exact geometryN0368 p hP hQ hs

theorem completeN0369 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0348)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0369 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0369,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0369_checked
  exact geometryN0369 p.lower hs

theorem completeN0370 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0348)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0370 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0370,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0370_checked
  exact geometryN0370 p.lower hs

theorem completeN0371 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0348)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0371 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0371,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0371_checked
  exact geometryN0371 p hP hQ hs

theorem completeN0372 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0348)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0372 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0372,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0372_checked
  exact geometryN0372 p.lower hs

theorem completeN0348 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0346)
    (gPQS : OrientHolds false (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0348 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0348,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) false gPQS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0348_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0372 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0371 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact completeN0370 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact completeN0369 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0368 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact completeN0367 p hP hQ hs sAPR sBPR sEPR sFPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeN0351 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeN0350 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact completeN0349 p hP hQ hs sAPR sBPR sEPR sFPR

theorem completeN0346 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0344)
    (gPQR : OrientHolds false (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0346 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0346,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) false gPQR]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0346_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQS | sPQS
  · exact completeN0348 p hP hQ hs sPQS
  · exact completeN0347 p hP hQ hs sPQS

theorem completeN0344 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0293)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0344 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0344,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0344_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQR | sPQR
  · exact completeN0346 p hP hQ hs sPQR
  · exact completeN0345 p hP hQ hs sPQR

theorem completeN0373 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsN0293)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialN0373 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0373,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0373_checked
  exact geometryN0373 p hP hQ hs

theorem completeN0293 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    (sHRS : OrientHolds false (Bracket.eval W (1,8,9))) : False := by
  have hall : AllHold (SFact.Holds W) initialN0293 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsN0293,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceN0293_checked
  rcases lt_or_gt_of_ne (p.noncollinear 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCRS | sCRS
  · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
    · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
      · exact p.not_upper_uniform false sHRS sCRS sERS sFRS
      · exact completeN0373 p hP hQ hs sHRS sCRS sERS sFRS
    · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
      · exact completeN0343 p hP hQ hs sHRS sCRS sERS sFRS
      · exact completeN0344 p hP hQ hs sHRS sCRS sERS sFRS
  · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
    · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
      · exact completeN0294 p hP hQ hs sHRS sCRS sERS sFRS
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
          false sHRS sCRS sERS sFRS
    · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
      · exact completeN0314 p hP hQ hs sHRS sCRS sERS sFRS
      · exact completeN0334 p hP hQ hs sHRS sCRS sERS sFRS

end

end Heilbronn.Ten.SixBoundary.ExactHull
