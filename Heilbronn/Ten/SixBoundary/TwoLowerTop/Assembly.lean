module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.LowerLines
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows01
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows02
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows03
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows04
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows05
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows06
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows07
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows08
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows09
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows10
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows11
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows12
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows13
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows14
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows15
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows16
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows17
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows18
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows19
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows20
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows21
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows22
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows23
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows24
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows25
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows26
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows27
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows28
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.GeometryRows29
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Clusters

/-! Exhaustive replay of the lower-line roots, upper words and cross words. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cover SignTrace TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

section

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => vertices a h b c e f X

private theorem completeX0040 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0039)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0040 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0040,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0040_checked
  exact geometryX0040 p hP hQ hs

private theorem completeX0041 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0039)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0041
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0042 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0039)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0042
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0043 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0039)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (5,8,9)) from
    Bracket.read_sound past conflictX0043
  exact (not_lt_of_ge gFRS.le) h

private theorem completeX0044 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0039)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0044
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0045 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0039)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0045
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0046 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0039)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (5,8,9)) from
    Bracket.read_sound past conflictX0046
  exact (not_lt_of_ge gFRS.le) h

private theorem completeX0050 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0049)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0050 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0050,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0050_checked
  exact geometryX0050 p hP hQ hs

private theorem completeX0051 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0049)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0051 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0051,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0051_checked
  exact geometryX0051 p hP hQ hs

private theorem completeX0054 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0053)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0054 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0054,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0054_checked
  exact geometryX0054 p hP hQ hs

private theorem completeX0056 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0055)
    (gAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0056 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0056,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) true gAEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0056_checked
  exact geometryX0056 p.lower hs

private theorem completeX0058 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0057)
    (gBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0058 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0058,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) true gBEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0058_checked
  exact geometryX0058 p.lower hs

private theorem completeX0060 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0059)
    (gAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0060 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0060,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) true gAFQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0060_checked
  exact geometryX0060 p hP hQ hs

private theorem completeX0061 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0059)
    (gAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0061 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0061,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) false gAFQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0061_checked
  exact geometryX0061 p hP hQ hs

private theorem completeX0059 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0057)
    (gBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0059 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0059,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) false gBEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0059_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAFQ | sAFQ
  · exact completeX0061 p hP hQ hs sAFQ
  · exact completeX0060 p hP hQ hs sAFQ

private theorem completeX0057 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0055)
    (gAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0057 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0057,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) false gAEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0057_checked
  rcases lt_or_gt_of_ne (p.noncollinear 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBEP | sBEP
  · exact completeX0059 p hP hQ hs sBEP
  · exact completeX0058 p hP hQ hs sBEP

private theorem completeX0055 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0053)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0055 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0055,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0055_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAEP | sAEP
  · exact completeX0057 p hP hQ hs sAEP
  · exact completeX0056 p hP hQ hs sAEP

private theorem completeX0062 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0053)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0062 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0062,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0062_checked
  exact geometryX0062 p hP hQ hs

private theorem completeX0063 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0053)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0063 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0063,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0063_checked
  exact geometryX0063 p.lower hs

private theorem completeX0064 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0053)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0064 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0064,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0064_checked
  exact geometryX0064 p hP hQ hs

private theorem completeX0065 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0053)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0065 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0065,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0065_checked
  exact geometryX0065 p.lower hs

private theorem completeX0053 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0052)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0053 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0053,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0053_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge sFPR.le) (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0065 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact completeX0064 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact completeX0063 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact completeX0062 p hP hQ hs sAPR sBPR sEPR sFPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge sFPR.le) (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0055 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact completeX0054 p hP hQ hs sAPR sBPR sEPR sFPR

private theorem completeX0068 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0067)
    (gAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0068 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0068,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) true gAEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0068_checked
  exact geometryX0068 p hP hQ hs

private theorem completeX0070 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0069)
    (gBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0070 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0070,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) true gBEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0070_checked
  exact geometryX0070 p hP hQ hs

private theorem completeX0071 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0069)
    (gBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0071 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0071,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) false gBEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0071_checked
  exact geometryX0071 p hP hQ hs

private theorem completeX0069 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0067)
    (gAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0069 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0069,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) false gAEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0069_checked
  rcases lt_or_gt_of_ne (p.noncollinear 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBEP | sBEP
  · exact completeX0071 p hP hQ hs sBEP
  · exact completeX0070 p hP hQ hs sBEP

private theorem completeX0067 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0066)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0067 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0067,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0067_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAEP | sAEP
  · exact completeX0069 p hP hQ hs sAEP
  · exact completeX0068 p hP hQ hs sAEP

private theorem completeX0072 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0066)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0072 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0072,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0072_checked
  exact geometryX0072 p hP hQ hs

private theorem completeX0073 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0066)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0073 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0073,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0073_checked
  exact geometryX0073 p hP hQ hs

private theorem completeX0066 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0052)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0066 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0066,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0066_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge sFPR.le) (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0073 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact (not_lt_of_ge sFPR.le) (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0072 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge sFPR.le) (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0067 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEPR

private theorem completeX0052 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0049)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0052 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0052,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0052_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0066 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sEQR sFQR
        · exact completeX0053 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAQR

private theorem completeX0049 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0048)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0049 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0049,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0049_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0052 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0051 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0050 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS

private theorem completeX0074 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0048)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0074 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0074,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0074_checked
  exact geometryX0074 p hP hQ hs

private theorem completeX0075 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0048)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0075 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0075,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0075_checked
  exact geometryX0075 p hP hQ hs

private theorem completeX0048 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0047)
    (gPRS : OrientHolds true (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0048 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0048,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) true gPRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0048_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0075 p hP hQ hs sAPS sBPS sEPS sFPS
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
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0074 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0049 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS

private theorem completeX0080 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0079)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0080 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0080,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0080_checked
  exact geometryX0080 p.lower hs

private theorem completeX0081 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0079)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0081 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0081,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0081_checked
  exact geometryX0081 p.lower hs

private theorem completeX0084 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0083)
    (gAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0084 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0084,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) true gAEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0084_checked
  exact geometryX0084 p.lower hs

private theorem completeX0086 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0085)
    (gBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0086 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0086,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) true gBEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0086_checked
  exact geometryX0086 p.lower hs

private theorem completeX0088 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0087)
    (gAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0088 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0088,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) true gAFQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0088_checked
  exact geometryX0088 p hP hQ hs

private theorem completeX0089 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0087)
    (gAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0089 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0089,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) false gAFQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0089_checked
  exact geometryX0089 p hP hQ hs

private theorem completeX0087 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0085)
    (gBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0087 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0087,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) false gBEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0087_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAFQ | sAFQ
  · exact completeX0089 p hP hQ hs sAFQ
  · exact completeX0088 p hP hQ hs sAFQ

private theorem completeX0085 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0083)
    (gAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0085 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0085,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) false gAEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0085_checked
  rcases lt_or_gt_of_ne (p.noncollinear 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBEP | sBEP
  · exact completeX0087 p hP hQ hs sBEP
  · exact completeX0086 p hP hQ hs sBEP

private theorem completeX0083 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0082)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0083 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0083,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0083_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAEP | sAEP
  · exact completeX0085 p hP hQ hs sAEP
  · exact completeX0084 p hP hQ hs sAEP

private theorem completeX0091 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0090)
    (gAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0091 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0091,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) true gAEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0091_checked
  exact geometryX0091 p hP hQ hs

private theorem completeX0093 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0092)
    (gBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0093 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0093,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) true gBEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0093_checked
  exact geometryX0093 p hP hQ hs

private theorem completeX0097 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0096)
    (gARS : OrientHolds true (Bracket.eval W (0,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0097 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0097,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,8,9) true gARS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0097_checked
  exact geometryX0097 p hP hQ hs

private theorem completeX0098 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0096)
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0098 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0098,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,8,9) false gARS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0098_checked
  exact geometryX0098 p hP hQ hs

private theorem completeX0096 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0095)
    (gEHR : OrientHolds true (Bracket.eval W (4,1,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0096 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0096,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (4,1,8) true gEHR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0096_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sARS | sARS
  · exact completeX0098 p hP hQ hs sARS
  · exact completeX0097 p hP hQ hs sARS

private theorem completeX0100 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0099)
    (gARS : OrientHolds true (Bracket.eval W (0,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0100 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0100,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,8,9) true gARS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0100_checked
  exact geometryX0100 p hP hQ hs

private theorem completeX0101 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0099)
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0101 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0101,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,8,9) false gARS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0101_checked
  exact geometryX0101 p hP hQ hs

private theorem completeX0099 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0095)
    (gEHR : OrientHolds false (Bracket.eval W (4,1,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0099 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0099,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (4,1,8) false gEHR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0099_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sARS | sARS
  · exact completeX0101 p hP hQ hs sARS
  · exact completeX0100 p hP hQ hs sARS

private theorem completeX0095 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0094)
    (gAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0095 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0095,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) true gAFQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0095_checked
  rcases lt_or_gt_of_ne (p.noncollinear 4 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEHR | sEHR
  · exact completeX0099 p hP hQ hs sEHR
  · exact completeX0096 p hP hQ hs sEHR

private theorem completeX0102 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0094)
    (gAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0102 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0102,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) false gAFQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0102_checked
  exact geometryX0102 p hP hQ hs

private theorem completeX0094 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0092)
    (gBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0094 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0094,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) false gBEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0094_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAFQ | sAFQ
  · exact completeX0102 p hP hQ hs sAFQ
  · exact completeX0095 p hP hQ hs sAFQ

private theorem completeX0092 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0090)
    (gAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0092 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0092,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) false gAEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0092_checked
  rcases lt_or_gt_of_ne (p.noncollinear 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBEP | sBEP
  · exact completeX0094 p hP hQ hs sBEP
  · exact completeX0093 p hP hQ hs sBEP

private theorem completeX0090 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0082)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0090 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0090,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0090_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAEP | sAEP
  · exact completeX0092 p hP hQ hs sAEP
  · exact completeX0091 p hP hQ hs sAEP

private theorem completeX0082 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0079)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0082 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0082,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0082_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0090 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sEQR sFQR
        · exact completeX0083 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAQR

private theorem completeX0079 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0078)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0079 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0079,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0079_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0082 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0081 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0080 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS

private theorem completeX0104 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0103)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0104 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0104,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0104_checked
  exact geometryX0104 p.lower hs

private theorem completeX0105 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0103)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0105 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0105,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0105_checked
  exact geometryX0105 p.lower hs

private theorem completeX0108 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0107)
    (gAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0108 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0108,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) true gAEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0108_checked
  exact geometryX0108 p.lower hs

private theorem completeX0110 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0109)
    (gBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0110 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0110,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) true gBEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0110_checked
  exact geometryX0110 p.lower hs

private theorem completeX0112 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0111)
    (gAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0112 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0112,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) true gAFQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0112_checked
  exact geometryX0112 p hP hQ hs

private theorem completeX0113 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0111)
    (gAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0113 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0113,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) false gAFQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0113_checked
  exact geometryX0113 p.lower hs

private theorem completeX0111 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0109)
    (gBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0111 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0111,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) false gBEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0111_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAFQ | sAFQ
  · exact completeX0113 p hP hQ hs sAFQ
  · exact completeX0112 p hP hQ hs sAFQ

private theorem completeX0109 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0107)
    (gAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0109 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0109,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) false gAEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0109_checked
  rcases lt_or_gt_of_ne (p.noncollinear 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBEP | sBEP
  · exact completeX0111 p hP hQ hs sBEP
  · exact completeX0110 p hP hQ hs sBEP

private theorem completeX0107 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0106)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0107 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0107,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0107_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAEP | sAEP
  · exact completeX0109 p hP hQ hs sAEP
  · exact completeX0108 p hP hQ hs sAEP

private theorem completeX0115 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0114)
    (gAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0115 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0115,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) true gAEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0115_checked
  exact geometryX0115 p hP hQ hs

private theorem completeX0117 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0116)
    (gBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0117 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0117,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) true gBEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0117_checked
  exact geometryX0117 p hP hQ hs

private theorem completeX0119 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0118)
    (gAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0119 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0119,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) true gAFQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0119_checked
  exact geometryX0119 p hP hQ hs

private theorem completeX0120 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0118)
    (gAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0120 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0120,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) false gAFQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0120_checked
  exact geometryX0120 p.lower hs

private theorem completeX0118 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0116)
    (gBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0118 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0118,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) false gBEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0118_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAFQ | sAFQ
  · exact completeX0120 p hP hQ hs sAFQ
  · exact completeX0119 p hP hQ hs sAFQ

private theorem completeX0116 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0114)
    (gAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0116 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0116,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) false gAEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0116_checked
  rcases lt_or_gt_of_ne (p.noncollinear 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBEP | sBEP
  · exact completeX0118 p hP hQ hs sBEP
  · exact completeX0117 p hP hQ hs sBEP

private theorem completeX0114 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0106)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0114 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0114,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0114_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAEP | sAEP
  · exact completeX0116 p hP hQ hs sAEP
  · exact completeX0115 p hP hQ hs sAEP

private theorem completeX0106 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0103)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0106 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0106,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0106_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0114 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sEQR sFQR
        · exact completeX0107 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAQR

private theorem completeX0103 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0078)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0103 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0103,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0103_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0106 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0105 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0104 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS

private theorem completeX0078 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0077)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0078 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0078,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0078_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge sAPR.le) (show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sAPR.le) (show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact (not_lt_of_ge sAPR.le) (show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))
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
        · exact (not_lt_of_ge sBPR.le) (show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sBPR.le) (show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact (not_lt_of_ge sBPR.le) (show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeX0103 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeX0079 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEPR

private theorem completeX0121 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0077)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0121 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0121,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0121_checked
  exact geometryX0121 p.lower hs

private theorem completeX0122 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0077)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0122 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0122,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0122_checked
  exact geometryX0122 p.lower hs

private theorem completeX0077 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0076)
    (gQRS : OrientHolds true (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0077 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0077,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) true gQRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0077_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0122 p hP hQ hs sAPS sBPS sEPS sFPS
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
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0121 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0078 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS

private theorem completeX0126 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0125)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0126 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0126,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0126_checked
  exact geometryX0126 p hP hQ hs

private theorem completeX0127 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0125)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0127 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0127,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0127_checked
  exact geometryX0127 p hP hQ hs

private theorem completeX0129 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0128)
    (gAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0129 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0129,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) true gAEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0129_checked
  exact geometryX0129 p hP hQ hs

private theorem completeX0131 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0130)
    (gBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0131 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0131,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) true gBEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0131_checked
  exact geometryX0131 p hP hQ hs

private theorem completeX0133 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0132)
    (gAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0133 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0133,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) true gAFQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0133_checked
  exact geometryX0133 p hP hQ hs

private theorem completeX0134 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0132)
    (gAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0134 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0134,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) false gAFQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0134_checked
  exact geometryX0134 p hP hQ hs

private theorem completeX0132 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0130)
    (gBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0132 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0132,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) false gBEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0132_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAFQ | sAFQ
  · exact completeX0134 p hP hQ hs sAFQ
  · exact completeX0133 p hP hQ hs sAFQ

private theorem completeX0130 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0128)
    (gAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0130 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0130,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) false gAEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0130_checked
  rcases lt_or_gt_of_ne (p.noncollinear 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBEP | sBEP
  · exact completeX0132 p hP hQ hs sBEP
  · exact completeX0131 p hP hQ hs sBEP

private theorem completeX0128 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0125)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0128 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0128,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0128_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAEP | sAEP
  · exact completeX0130 p hP hQ hs sAEP
  · exact completeX0129 p hP hQ hs sAEP

private theorem completeX0125 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0124)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0125 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0125,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0125_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0128 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact completeX0127 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0126 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR

private theorem completeX0136 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0135)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0136 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0136,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0136_checked
  exact geometryX0136 p hP hQ hs

private theorem completeX0137 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0135)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0137 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0137,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0137_checked
  exact geometryX0137 p hP hQ hs

private theorem completeX0139 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0138)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0139 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0139,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0139_checked
  exact geometryX0139 p.lower hs

private theorem completeX0140 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0138)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0140 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0140,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0140_checked
  exact geometryX0140 p hP hQ hs

private theorem completeX0141 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0138)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0141 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0141,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0141_checked
  exact geometryX0141 p.lower hs

private theorem completeX0142 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0138)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0142 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0142,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0142_checked
  exact geometryX0142 p hP hQ hs

private theorem completeX0144 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0143)
    (gAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0144 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0144,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) true gAEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0144_checked
  exact geometryX0144 p hP hQ hs

private theorem completeX0146 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0145)
    (gBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0146 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0146,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) true gBEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0146_checked
  exact geometryX0146 p hP hQ hs

private theorem completeX0148 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0147)
    (gAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0148 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0148,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) true gAFQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0148_checked
  exact geometryX0148 p hP hQ hs

private theorem completeX0149 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0147)
    (gAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0149 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0149,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,7) false gAFQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0149_checked
  exact geometryX0149 p.lower hs

private theorem completeX0147 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0145)
    (gBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0147 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0147,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (2,4,6) false gBEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0147_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAFQ | sAFQ
  · exact completeX0149 p hP hQ hs sAFQ
  · exact completeX0148 p hP hQ hs sAFQ

private theorem completeX0145 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0143)
    (gAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0145 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0145,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,4,6) false gAEP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0145_checked
  rcases lt_or_gt_of_ne (p.noncollinear 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBEP | sBEP
  · exact completeX0147 p hP hQ hs sBEP
  · exact completeX0146 p hP hQ hs sBEP

private theorem completeX0143 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0138)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0143 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0143,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0143_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAEP | sAEP
  · exact completeX0145 p hP hQ hs sAEP
  · exact completeX0144 p hP hQ hs sAEP

private theorem completeX0150 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0138)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0150 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0150,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0150_checked
  exact geometryX0150 p hP hQ hs

private theorem completeX0138 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0135)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0138 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0138,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0138_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeX0150 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeX0143 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact completeX0142 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeX0141 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeX0140 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeX0139 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR

private theorem completeX0135 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0124)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0135 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0135,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0135_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0138 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0137 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0136 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS

private theorem completeX0124 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0123)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0124 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0124,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0124_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge sAPR.le) (show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sAPR.le) (show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact (not_lt_of_ge sAPR.le) (show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))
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
        · exact (not_lt_of_ge sBPR.le) (show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sBPR.le) (show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact (not_lt_of_ge sBPR.le) (show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeX0135 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeX0125 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEPR

private theorem completeX0151 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0123)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0151 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0151,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0151_checked
  exact geometryX0151 p hP hQ hs

private theorem completeX0152 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0123)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0152 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0152,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0152_checked
  exact geometryX0152 p hP hQ hs

private theorem completeX0123 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0076)
    (gQRS : OrientHolds false (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0123 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0123,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) false gQRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0123_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0152 p hP hQ hs sAPS sBPS sEPS sFPS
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
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0151 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0124 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS

private theorem completeX0076 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0047)
    (gPRS : OrientHolds false (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0076 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0076,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) false gPRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0076_checked
  rcases lt_or_gt_of_ne (p.noncollinear 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sQRS | sQRS
  · exact completeX0123 p hP hQ hs sQRS
  · exact completeX0077 p hP hQ hs sQRS

private theorem completeX0047 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0039)
    (gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0047 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0047,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) true gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0047_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPRS | sPRS
  · exact completeX0076 p hP hQ hs sPRS
  · exact completeX0048 p hP hQ hs sPRS

private theorem completeX0153 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0039)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0153
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0154 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0039)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (5,8,9)) from
    Bracket.read_sound past conflictX0154
  exact (not_lt_of_ge gFRS.le) h

private theorem completeX0155 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0039)
    (gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0155 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0155,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) true gHRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0155_checked
  exact geometryX0155 p hP hQ hs

private theorem completeX0156 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0039)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0156
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0039 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0039 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0039,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0039_checked
  rcases lt_or_gt_of_ne (p.noncollinear 1 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sHRS | sHRS
  · rcases lt_or_gt_of_ne (p.noncollinear 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCRS | sCRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact p.not_upper_uniform false sHRS sCRS sERS sFRS
        · exact completeX0040 p hP hQ hs sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0041 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0042 p hP hQ hs sHRS sCRS sERS sFRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0043 p hP hQ hs sHRS sCRS sERS sFRS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            false sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0044 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0045 p hP hQ hs sHRS sCRS sERS sFRS
  · rcases lt_or_gt_of_ne (p.noncollinear 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCRS | sCRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0046 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0047 p hP hQ hs sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true sHRS sCRS sERS sFRS
        · exact completeX0153 p hP hQ hs sHRS sCRS sERS sFRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0154 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0155 p hP hQ hs sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0156 p hP hQ hs sHRS sCRS sERS sFRS
        · exact p.not_upper_uniform true sHRS sCRS sERS sFRS

private theorem completeX0001 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0000)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0001 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0001,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0001_checked
  exact geometryX0001 p hP hQ hs

private theorem completeX0002 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0000)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0002
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0003 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0000)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0003
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0004 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0000)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (5,8,9)) from
    Bracket.read_sound past conflictX0004
  exact (not_lt_of_ge gFRS.le) h

private theorem completeX0005 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0000)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0005
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0006 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0000)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0006
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0007 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0000)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (5,8,9)) from
    Bracket.read_sound past conflictX0007
  exact (not_lt_of_ge gFRS.le) h

private theorem completeX0009 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0008)
    (gPQR : OrientHolds true (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0009 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0009,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) true gPQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0009_checked
  exact geometryX0009 p hP hQ hs

private theorem completeX0012 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0011)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0012 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0012,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0012_checked
  exact geometryX0012 p hP hQ hs

private theorem completeX0013 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0011)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0013 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0013,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0013_checked
  exact geometryX0013 p hP hQ hs

private theorem completeX0014 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0011)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0014 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0014,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0014_checked
  exact geometryX0014 p hP hQ hs

private theorem completeX0011 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0010)
    (gPRS : OrientHolds true (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0011 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0011,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) true gPRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0011_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0014 p hP hQ hs sAPS sBPS sEPS sFPS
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
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0013 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0012 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS

private theorem completeX0016 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0015)
    (gQRS : OrientHolds true (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0016 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0016,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) true gQRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0016_checked
  exact geometryX0016 p hP hQ hs

private theorem completeX0020 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0019)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0020 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0020,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0020_checked
  exact geometryX0020 p hP hQ hs

private theorem completeX0021 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0019)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0021 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0021,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0021_checked
  exact geometryX0021 p hP hQ hs

private theorem completeX0022 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0019)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0022 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0022,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0022_checked
  exact geometryX0022 p hP hQ hs

private theorem completeX0019 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0018)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0019 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0019,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0019_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0022 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact completeX0021 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0020 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR

private theorem completeX0024 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0023)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0024 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0024,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0024_checked
  exact geometryX0024 p hP hQ hs

private theorem completeX0025 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0023)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0025 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0025,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0025_checked
  exact geometryX0025 p hP hQ hs

private theorem completeX0027 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0026)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0027 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0027,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0027_checked
  exact geometryX0027 p.lower hs

private theorem completeX0028 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0026)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0028 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0028,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0028_checked
  exact geometryX0028 p hP hQ hs

private theorem completeX0029 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0026)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0029 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0029,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0029_checked
  exact geometryX0029 p.lower hs

private theorem completeX0030 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0026)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0030 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0030,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0030_checked
  exact geometryX0030 p hP hQ hs

private theorem completeX0031 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0026)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0031 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0031,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0031_checked
  exact geometryX0031 p hP hQ hs

private theorem completeX0032 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0026)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0032 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0032,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0032_checked
  exact geometryX0032 p hP hQ hs

private theorem completeX0026 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0023)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0026 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0026,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0026_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeX0032 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeX0031 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact completeX0030 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeX0029 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeX0028 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeX0027 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR

private theorem completeX0023 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0018)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0023 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0023,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) true gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0023_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0026 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0025 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0024 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS

private theorem completeX0018 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0017)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0018 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0018,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) true gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0018_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge sAPR.le) (show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sAPR.le) (show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact (not_lt_of_ge sAPR.le) (show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))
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
        · exact (not_lt_of_ge sBPR.le) (show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sBPR.le) (show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact (not_lt_of_ge sBPR.le) (show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeX0023 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeX0019 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEPR

private theorem completeX0033 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0017)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0033 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0033,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0033_checked
  exact geometryX0033 p hP hQ hs

private theorem completeX0034 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0017)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0034 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0034,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0034_checked
  exact geometryX0034 p hP hQ hs

private theorem completeX0017 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0015)
    (gQRS : OrientHolds false (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0017 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0017,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) false gQRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0017_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0034 p hP hQ hs sAPS sBPS sEPS sFPS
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
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0033 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0018 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS

private theorem completeX0015 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0010)
    (gPRS : OrientHolds false (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0015 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0015,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) false gPRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0015_checked
  rcases lt_or_gt_of_ne (p.noncollinear 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sQRS | sQRS
  · exact completeX0017 p hP hQ hs sQRS
  · exact completeX0016 p hP hQ hs sQRS

private theorem completeX0010 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0008)
    (gPQR : OrientHolds false (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0010 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0010,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) false gPQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0010_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPRS | sPRS
  · exact completeX0015 p hP hQ hs sPRS
  · exact completeX0011 p hP hQ hs sPRS

private theorem completeX0008 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0000)
    (gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0008 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0008,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) true gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0008_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQR | sPQR
  · exact completeX0010 p hP hQ hs sPQR
  · exact completeX0009 p hP hQ hs sPQR

private theorem completeX0035 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0000)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0035
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0036 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0000)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (5,8,9)) from
    Bracket.read_sound past conflictX0036
  exact (not_lt_of_ge gFRS.le) h

private theorem completeX0037 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0000)
    (gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0037 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0037,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) true gHRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0037_checked
  exact geometryX0037 p hP hQ hs

private theorem completeX0038 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0000)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0038
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0000 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0000 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0000,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0000_checked
  rcases lt_or_gt_of_ne (p.noncollinear 1 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sHRS | sHRS
  · rcases lt_or_gt_of_ne (p.noncollinear 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCRS | sCRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact p.not_upper_uniform false sHRS sCRS sERS sFRS
        · exact completeX0001 p hP hQ hs sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0002 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0003 p hP hQ hs sHRS sCRS sERS sFRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0004 p hP hQ hs sHRS sCRS sERS sFRS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            false sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0005 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0006 p hP hQ hs sHRS sCRS sERS sFRS
  · rcases lt_or_gt_of_ne (p.noncollinear 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCRS | sCRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0007 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0008 p hP hQ hs sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true sHRS sCRS sERS sFRS
        · exact completeX0035 p hP hQ hs sHRS sCRS sERS sFRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0036 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0037 p hP hQ hs sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0038 p hP hQ hs sHRS sCRS sERS sFRS
        · exact p.not_upper_uniform true sHRS sCRS sERS sFRS

private theorem completeX0157 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0157 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0157,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0157_checked
  exact geometryX0157 p hP hQ hs

private theorem completeX0158 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0158 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0158,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0158_checked
  exact geometryX0158 p hP hQ hs

private theorem completeX0159 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0159 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0159,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0159_checked
  exact geometryX0159 p hP hQ hs

private theorem completeX0160 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0160 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0160,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0160_checked
  exact geometryX0160 p hP hQ hs

private theorem completeX0162 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0161)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0162 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0162,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0162_checked
  exact geometryX0162 p hP hQ hs

private theorem completeX0163 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0161)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0163
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0164 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0161)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0164
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0165 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0161)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (5,8,9)) from
    Bracket.read_sound past conflictX0165
  exact (not_lt_of_ge gFRS.le) h

private theorem completeX0166 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0161)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0166
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0167 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0161)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0167
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0168 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0161)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (5,8,9)) from
    Bracket.read_sound past conflictX0168
  exact (not_lt_of_ge gFRS.le) h

private theorem completeX0173 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0172)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0173 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0173,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0173_checked
  exact geometryX0173 p.lower hs

private theorem completeX0175 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0174)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0175 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0175,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0175_checked
  exact geometryX0175 p hP hQ hs

private theorem completeX0177 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0176)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0177 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0177,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0177_checked
  exact geometryX0177 p hP hQ hs

private theorem completeX0179 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0178)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0179 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0179,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0179_checked
  exact geometryX0179 p hP hQ hs

private theorem completeX0181 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0180)
    (gAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0181 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0181,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,6) true gAFP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0181_checked
  exact geometryX0181 p hP hQ hs

private theorem completeX0182 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0180)
    (gAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0182 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0182,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (0,5,6) false gAFP]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0182_checked
  exact geometryX0182 p hP hQ hs

private theorem completeX0180 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0178)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0180 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0180,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0180_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAFP | sAFP
  · exact completeX0182 p hP hQ hs sAFP
  · exact completeX0181 p hP hQ hs sAFP

private theorem completeX0178 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0176)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0178 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0178,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0178_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sAQS.le) (show OrientHolds true (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sAQS.le) (show OrientHolds true (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sAQS sEQS sFQS
        · exact (not_lt_of_ge sAQS.le) (show OrientHolds true (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel))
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
        · exact completeX0180 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0179 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS

private theorem completeX0183 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0176)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0183 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0183,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0183_checked
  exact geometryX0183 p hP hQ hs

private theorem completeX0176 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0174)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0176 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0176,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0176_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0183 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact completeX0178 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0177 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR

private theorem completeX0174 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0172)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0174 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0174,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0174_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge sFPR.le) (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0176 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact completeX0175 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR

private theorem completeX0172 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0171)
    (gQRS : OrientHolds true (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0172 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0172,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) true gQRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0172_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0174 p hP hQ hs sAPS sBPS sEPS sFPS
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
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0173 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS

private theorem completeX0185 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0184)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0185 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0185,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0185_checked
  exact geometryX0185 p.lower hs

private theorem completeX0187 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0186)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0187 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0187,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0187_checked
  exact geometryX0187 p hP hQ hs

private theorem completeX0190 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0189)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0190 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0190,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0190_checked
  exact geometryX0190 p hP hQ hs

private theorem completeX0191 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0189)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0191 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0191,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0191_checked
  exact geometryX0191 p hP hQ hs

private theorem completeX0189 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0188)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0189 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0189,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0189_checked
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
        · exact (not_lt_of_ge sBQR.le) (show OrientHolds true (Bracket.eval W (2,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sBQR.le) (show OrientHolds true (Bracket.eval W (2,7,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge sBQR.le) (show OrientHolds true (Bracket.eval W (2,7,8)) from Bracket.read_sound hs (by decide +kernel))
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeX0191 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeX0190 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR

private theorem completeX0192 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0188)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0192 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0192,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0192_checked
  exact geometryX0192 p hP hQ hs

private theorem completeX0193 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0188)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0193 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0193,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0193_checked
  exact geometryX0193 p.lower hs

private theorem completeX0188 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0186)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0188 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0188,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0188_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0193 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0192 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0189 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS

private theorem completeX0186 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0184)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0186 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0186,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0186_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge sFPR.le) (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0188 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact completeX0187 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR

private theorem completeX0184 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0171)
    (gQRS : OrientHolds false (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0184 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0184,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) false gQRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0184_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0186 p hP hQ hs sAPS sBPS sEPS sFPS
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
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0185 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS

private theorem completeX0171 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0170)
    (gPRS : OrientHolds true (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0171 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0171,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) true gPRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0171_checked
  rcases lt_or_gt_of_ne (p.noncollinear 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sQRS | sQRS
  · exact completeX0184 p hP hQ hs sQRS
  · exact completeX0172 p hP hQ hs sQRS

private theorem completeX0195 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0194)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0195 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0195,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0195_checked
  exact geometryX0195 p hP hQ hs

private theorem completeX0199 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0198)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0199 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0199,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0199_checked
  exact geometryX0199 p hP hQ hs

private theorem completeX0200 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0198)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0200 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0200,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0200_checked
  exact geometryX0200 p hP hQ hs

private theorem completeX0198 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0197)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0198 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0198,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0198_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge sFPR.le) (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0200 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact (not_lt_of_ge sFPR.le) (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0199 p hP hQ hs sAPR sBPR sEPR sFPR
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

private theorem completeX0202 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0201)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0202 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0202,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0202_checked
  exact geometryX0202 p.lower hs

private theorem completeX0203 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0201)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0203 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0203,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0203_checked
  exact geometryX0203 p hP hQ hs

private theorem completeX0204 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0201)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0204 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0204,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0204_checked
  exact geometryX0204 p hP hQ hs

private theorem completeX0205 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0201)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0205 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0205,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0205_checked
  exact geometryX0205 p hP hQ hs

private theorem completeX0201 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0197)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0201 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0201,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0201_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeX0205 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeX0204 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact completeX0203 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeX0202 p hP hQ hs sAPR sBPR sEPR sFPR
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

private theorem completeX0197 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0196)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0197 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0197,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0197_checked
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
        · exact (not_lt_of_ge sBQR.le) (show OrientHolds true (Bracket.eval W (2,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact (not_lt_of_ge sBQR.le) (show OrientHolds true (Bracket.eval W (2,7,8)) from Bracket.read_sound hs (by decide +kernel))
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge sBQR.le) (show OrientHolds true (Bracket.eval W (2,7,8)) from Bracket.read_sound hs (by decide +kernel))
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeX0201 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeX0198 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR

private theorem completeX0207 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0206)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0207 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0207,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0207_checked
  exact geometryX0207 p hP hQ hs

private theorem completeX0208 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0206)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0208 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0208,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0208_checked
  exact geometryX0208 p hP hQ hs

private theorem completeX0210 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0209)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0210 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0210,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0210_checked
  exact geometryX0210 p hP hQ hs

private theorem completeX0211 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0209)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0211 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0211,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0211_checked
  exact geometryX0211 p hP hQ hs

private theorem completeX0212 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0209)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0212 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0212,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0212_checked
  exact geometryX0212 p hP hQ hs

private theorem completeX0213 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0209)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0213 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0213,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0213_checked
  exact geometryX0213 p hP hQ hs

private theorem completeX0209 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0206)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0209 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0209,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0209_checked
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
        · exact completeX0213 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeX0212 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeX0211 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeX0210 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR

private theorem completeX0214 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0206)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0214 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0214,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0214_checked
  exact geometryX0214 p hP hQ hs

private theorem completeX0206 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0196)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0206 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0206,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0206_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeX0214 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeX0209 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact completeX0208 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeX0207 p hP hQ hs sAPR sBPR sEPR sFPR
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

private theorem completeX0215 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0196)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0215 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0215,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0215_checked
  exact geometryX0215 p hP hQ hs

private theorem completeX0196 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0194)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0196 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0196,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0196_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0215 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0206 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0197 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS

private theorem completeX0194 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0170)
    (gPRS : OrientHolds false (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0194 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0194,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) false gPRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0194_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0196 p hP hQ hs sAPS sBPS sEPS sFPS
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
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0195 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS

private theorem completeX0170 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0169)
    (gPQR : OrientHolds true (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0170 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0170,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) true gPQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0170_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPRS | sPRS
  · exact completeX0194 p hP hQ hs sPRS
  · exact completeX0171 p hP hQ hs sPRS

private theorem completeX0216 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0169)
    (gPQR : OrientHolds false (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0216 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0216,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) false gPQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0216_checked
  exact geometryX0216 p hP hQ hs

private theorem completeX0169 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0161)
    (gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0169 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0169,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) true gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0169_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQR | sPQR
  · exact completeX0216 p hP hQ hs sPQR
  · exact completeX0170 p hP hQ hs sPQR

private theorem completeX0217 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0161)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0217
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0218 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0161)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (5,8,9)) from
    Bracket.read_sound past conflictX0218
  exact (not_lt_of_ge gFRS.le) h

private theorem completeX0219 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0161)
    (gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0219 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0219,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) true gHRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0219_checked
  exact geometryX0219 p hP hQ hs

private theorem completeX0220 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0161)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0220
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0161 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0161 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0161,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0161_checked
  rcases lt_or_gt_of_ne (p.noncollinear 1 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sHRS | sHRS
  · rcases lt_or_gt_of_ne (p.noncollinear 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCRS | sCRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact p.not_upper_uniform false sHRS sCRS sERS sFRS
        · exact completeX0162 p hP hQ hs sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0163 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0164 p hP hQ hs sHRS sCRS sERS sFRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0165 p hP hQ hs sHRS sCRS sERS sFRS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            false sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0166 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0167 p hP hQ hs sHRS sCRS sERS sFRS
  · rcases lt_or_gt_of_ne (p.noncollinear 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCRS | sCRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0168 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0169 p hP hQ hs sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true sHRS sCRS sERS sFRS
        · exact completeX0217 p hP hQ hs sHRS sCRS sERS sFRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0218 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0219 p hP hQ hs sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0220 p hP hQ hs sHRS sCRS sERS sFRS
        · exact p.not_upper_uniform true sHRS sCRS sERS sFRS

private theorem completeX0222 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0221)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0222 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0222,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0222_checked
  exact geometryX0222 p hP hQ hs

private theorem completeX0223 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0221)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0223
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0224 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0221)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0224
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0225 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0221)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (5,8,9)) from
    Bracket.read_sound past conflictX0225
  exact (not_lt_of_ge gFRS.le) h

private theorem completeX0226 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0221)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0226
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0227 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0221)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0227
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0228 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0221)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (5,8,9)) from
    Bracket.read_sound past conflictX0228
  exact (not_lt_of_ge gFRS.le) h

private theorem completeX0232 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0231)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0232 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0232,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0232_checked
  exact geometryX0232 p hP hQ hs

private theorem completeX0235 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0234)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0235 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0235,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0235_checked
  exact geometryX0235 p hP hQ hs

private theorem completeX0237 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0236)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0237 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0237,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0237_checked
  exact geometryX0237 p hP hQ hs

private theorem completeX0238 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0236)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0238 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0238,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0238_checked
  exact geometryX0238 p hP hQ hs

private theorem completeX0239 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0236)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0239 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0239,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0239_checked
  exact geometryX0239 p hP hQ hs

private theorem completeX0240 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0236)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0240 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0240,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0240_checked
  exact geometryX0240 p.lower hs

private theorem completeX0236 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0234)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0236 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0236,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0236_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0240 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sEQR sFQR
        · exact completeX0239 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact completeX0238 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact completeX0237 p hP hQ hs sAQR sBQR sEQR sFQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBQR

private theorem completeX0241 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0234)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0241 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0241,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0241_checked
  exact geometryX0241 p hP hQ hs

private theorem completeX0234 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0233)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0234 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0234,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0234_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0241 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0236 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0235 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS

private theorem completeX0243 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0242)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0243 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0243,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0243_checked
  exact geometryX0243 p hP hQ hs

private theorem completeX0244 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0242)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0244 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0244,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0244_checked
  exact geometryX0244 p hP hQ hs

private theorem completeX0245 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0242)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0245 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0245,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0245_checked
  exact geometryX0245 p hP hQ hs

private theorem completeX0242 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0233)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0242 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0242,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0242_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0245 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact completeX0244 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact (not_lt_of_ge sFQR.le) (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0243 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR

private theorem completeX0233 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0231)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0233 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0233,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0233_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge sFPR.le) (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0242 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact completeX0234 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR

private theorem completeX0231 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0230)
    (gQRS : OrientHolds true (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0231 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0231,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) true gQRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0231_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0233 p hP hQ hs sAPS sBPS sEPS sFPS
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
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0232 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS

private theorem completeX0247 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0246)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0247 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0247,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0247_checked
  exact geometryX0247 p.lower hs

private theorem completeX0250 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0249)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0250 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0250,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0250_checked
  exact geometryX0250 p hP hQ hs

private theorem completeX0251 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0249)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0251 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0251,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0251_checked
  exact geometryX0251 p hP hQ hs

private theorem completeX0252 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0249)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0252 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0252,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0252_checked
  exact geometryX0252 p.lower hs

private theorem completeX0249 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0248)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0249 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0249,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0249_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0252 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0251 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0250 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS

private theorem completeX0254 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0253)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0254 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0254,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0254_checked
  exact geometryX0254 p hP hQ hs

private theorem completeX0255 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0253)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0255 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0255,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0255_checked
  exact geometryX0255 p hP hQ hs

private theorem completeX0256 (p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0253)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0256 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0256,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0256_checked
  exact geometryX0256 p.lower hs

private theorem completeX0253 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0248)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0253 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0253,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0253_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0256 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0255 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0254 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS

private theorem completeX0248 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0246)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0248 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0248,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0248_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge sFPR.le) (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0253 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact completeX0249 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sAPR

private theorem completeX0246 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0230)
    (gQRS : OrientHolds false (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0246 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0246,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) false gQRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0246_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0248 p hP hQ hs sAPS sBPS sEPS sFPS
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
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0247 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS

private theorem completeX0230 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0229)
    (gPRS : OrientHolds true (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0230 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0230,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) true gPRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0230_checked
  rcases lt_or_gt_of_ne (p.noncollinear 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sQRS | sQRS
  · exact completeX0246 p hP hQ hs sQRS
  · exact completeX0231 p hP hQ hs sQRS

private theorem completeX0258 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0257)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0258 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0258,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0258_checked
  exact geometryX0258 p hP hQ hs

private theorem completeX0260 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0259)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0260 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0260,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0260_checked
  exact geometryX0260 p hP hQ hs

private theorem completeX0261 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0259)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0261 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0261,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0261_checked
  exact geometryX0261 p hP hQ hs

private theorem completeX0262 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0259)
    (gAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds true (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0262 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0262,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) false gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) true gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0262_checked
  exact geometryX0262 p hP hQ hs

private theorem completeX0259 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0257)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds true (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0259 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0259,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) true gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0259_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQS | sAQS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQS | sBQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0262 p hP hQ hs sAQS sBQS sEQS sFQS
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
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0261 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact (not_lt_of_ge sFQS.le) (show OrientHolds true (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0260 p hP hQ hs sAQS sBQS sEQS sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS

private theorem completeX0257 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0229)
    (gPRS : OrientHolds false (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0257 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0257,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) false gPRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0257_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0259 p hP hQ hs sAPS sBPS sEPS sFPS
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
        · exact (not_lt_of_ge sFPS.le) (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
        · exact completeX0258 p hP hQ hs sAPS sBPS sEPS sFPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) sBPS sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel)) sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sBPS

private theorem completeX0229 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0221)
    (gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0229 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0229,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) true gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0229_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPRS | sPRS
  · exact completeX0257 p hP hQ hs sPRS
  · exact completeX0230 p hP hQ hs sPRS

private theorem completeX0263 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0221)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0263
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0264 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0221)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (5,8,9)) from
    Bracket.read_sound past conflictX0264
  exact (not_lt_of_ge gFRS.le) h

private theorem completeX0265 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0221)
    (gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0265 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0265,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) true gHRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0265_checked
  exact geometryX0265 p hP hQ hs

private theorem completeX0266 (_p : Placement a h b c e f X)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0221)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0266
  exact (not_lt_of_ge h.le) gERS

private theorem completeX0221 (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0221 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0221,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0221_checked
  rcases lt_or_gt_of_ne (p.noncollinear 1 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sHRS | sHRS
  · rcases lt_or_gt_of_ne (p.noncollinear 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCRS | sCRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact p.not_upper_uniform false sHRS sCRS sERS sFRS
        · exact completeX0222 p hP hQ hs sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0223 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0224 p hP hQ hs sHRS sCRS sERS sFRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0225 p hP hQ hs sHRS sCRS sERS sFRS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            false sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0226 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0227 p hP hQ hs sHRS sCRS sERS sFRS
  · rcases lt_or_gt_of_ne (p.noncollinear 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCRS | sCRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0228 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0229 p hP hQ hs sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true sHRS sCRS sERS sFRS
        · exact completeX0263 p hP hQ hs sHRS sCRS sERS sFRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0264 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0265 p hP hQ hs sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0266 p hP hQ hs sHRS sCRS sERS sFRS
        · exact p.not_upper_uniform true sHRS sCRS sERS sFRS

theorem rootsITcentral (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (sa : OrientHolds true (Bracket.eval W (0,6,7)))
    (sb : OrientHolds true (Bracket.eval W (2,6,7)))
    (sh : OrientHolds false (Bracket.eval W (1,6,7)))
    : False := by
  have hs := startingSigns_hold (mixed := false) p hP hQ
  rcases lt_or_gt_of_ne (p.noncollinear 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCPQ | sCPQ
  · rcases lt_or_gt_of_ne (p.noncollinear 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPQ | sEPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeX0039 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,3,5)) from Bracket.read_sound hs (by decide +kernel))
          false sh sa sCPQ sFPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,3,4)) from Bracket.read_sound hs (by decide +kernel))
          false sh sa sCPQ sEPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,3,4)) from Bracket.read_sound hs (by decide +kernel))
          false sh sa sCPQ sEPQ
  · rcases lt_or_gt_of_ne (p.noncollinear 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPQ | sEPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeX0000 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
          false sh sa sEPQ sFPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeX0157 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact completeX0158 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ

theorem rootsITmixed (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    : False := by
  obtain ⟨sh,sb⟩ := p.lower.mixed_line_ends hP hQ
  have sa := p.lower.mixed_left_negative hP hQ
  have hs := startingSigns_hold (mixed := true) p hP hQ
  rcases lt_or_gt_of_ne (p.noncollinear 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCPQ | sCPQ
  · rcases lt_or_gt_of_ne (p.noncollinear 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPQ | sEPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeX0159 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact completeX0160 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
          true sh sa sEPQ sFPQ
      · exact completeX0161 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
  · rcases lt_or_gt_of_ne (p.noncollinear 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPQ | sEPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,3,4)) from Bracket.read_sound hs (by decide +kernel))
          true sh sa sCPQ sEPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,3,4)) from Bracket.read_sound hs (by decide +kernel))
          true sh sa sCPQ sEPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,3,5)) from Bracket.read_sound hs (by decide +kernel))
          true sh sa sCPQ sFPQ
      · exact completeX0221 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ

end

end Heilbronn.Ten.SixBoundary.TwoLowerTop
