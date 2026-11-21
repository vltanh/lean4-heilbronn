module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.LowerLines
public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Rows

/-! Exhaustive replay of the lower-line roots, upper words and cross words. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cover SignTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 0

section

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => vertices a h b c e f X

private theorem completeX0000 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .right false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0000 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0000,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0000_checked
  exact geometryX0000 p hP hQ hs

private theorem completeX0001 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .right false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0001 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0001,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0001_checked
  exact geometryX0001 p hP hQ hs

private theorem completeX0002 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .right false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0002 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0002,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0002_checked
  exact geometryX0002 p hP hQ hs

private theorem completeX0003 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .right false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0003 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0003,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0003_checked
  exact geometryX0003 p hP hQ hs

private theorem completeX0004 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .right true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0004 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0004,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0004_checked
  exact geometryX0004 p hP hQ hs

private theorem completeX0005 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .right true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0005 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0005,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0005_checked
  exact geometryX0005 p hP hQ hs

private theorem completeX0007 (_p : Placement a h b c e f X .right)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0006)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0007
  exact (not_lt_of_ge gERS.le) h

private theorem completeX0010 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0009)
    (gPQS : OrientHolds true (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0010 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0010,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) true gPQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0010_checked
  exact geometryX0010 p hP hQ hs

private theorem completeX0011 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0009)
    (gPQS : OrientHolds false (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0011 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0011,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) false gPQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0011_checked
  exact geometryX0011 p hP hQ hs

private theorem completeX0009 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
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
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQS | sPQS
  · exact completeX0011 p hP hQ hs sPQS
  · exact completeX0010 p hP hQ hs sPQS

private theorem completeX0012 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0008)
    (gPQR : OrientHolds false (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0012 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0012,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) false gPQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0012_checked
  exact geometryX0012 p hP hQ hs

private theorem completeX0008 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0006)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0008 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0008,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0008_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQR | sPQR
  · exact completeX0012 p hP hQ hs sPQR
  · exact completeX0009 p hP hQ hs sPQR

private theorem completeX0015 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0014)
    (gPQS : OrientHolds true (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0015 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0015,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) true gPQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0015_checked
  exact geometryX0015 p hP hQ hs

private theorem completeX0016 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0014)
    (gPQS : OrientHolds false (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0016 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0016,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) false gPQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0016_checked
  exact geometryX0016 p hP hQ hs

private theorem completeX0014 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0013)
    (gPQR : OrientHolds true (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0014 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0014,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) true gPQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0014_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQS | sPQS
  · exact completeX0016 p hP hQ hs sPQS
  · exact completeX0015 p hP hQ hs sPQS

private theorem completeX0017 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0013)
    (gPQR : OrientHolds false (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0017 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0017,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) false gPQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0017_checked
  exact geometryX0017 p hP hQ hs

private theorem completeX0013 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0006)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0013 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0013,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0013_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQR | sPQR
  · exact completeX0017 p hP hQ hs sPQR
  · exact completeX0014 p hP hQ hs sPQR

private theorem completeX0018 (_p : Placement a h b c e f X .right)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0006)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (3,8,9)) from
    Bracket.read_sound past conflictX0018
  exact (not_lt_of_ge h.le) gCRS

private theorem completeX0019 (_p : Placement a h b c e f X .right)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0006)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (3,8,9)) from
    Bracket.read_sound past conflictX0019
  exact (not_lt_of_ge h.le) gCRS

private theorem completeX0020 (_p : Placement a h b c e f X .right)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0006)
    (_gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (3,8,9)) from
    Bracket.read_sound past conflictX0020
  exact (not_lt_of_ge h.le) gCRS

private theorem completeX0021 (_p : Placement a h b c e f X .right)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0006)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0021
  exact (not_lt_of_ge gERS.le) h

private theorem completeX0022 (_p : Placement a h b c e f X .right)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0006)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (4,8,9)) from
    Bracket.read_sound past conflictX0022
  exact (not_lt_of_ge gERS.le) h

private theorem completeX0027 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0026)
    (gQRS : OrientHolds true (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0027 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0027,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) true gQRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0027_checked
  exact geometryX0027 p hP hQ hs

private theorem completeX0028 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0026)
    (gQRS : OrientHolds false (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0028 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0028,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) false gQRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0028_checked
  exact geometryX0028 p hP hQ hs

private theorem completeX0026 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0025)
    (gPRS : OrientHolds true (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0026 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0026,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) true gPRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0026_checked
  rcases lt_or_gt_of_ne (p.noncollinear 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sQRS | sQRS
  · exact completeX0028 p hP hQ hs sQRS
  · exact completeX0027 p hP hQ hs sQRS

private theorem completeX0029 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0025)
    (gPRS : OrientHolds false (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0029 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0029,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) false gPRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0029_checked
  exact geometryX0029 p hP hQ hs

private theorem completeX0025 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0024)
    (gPQS : OrientHolds true (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0025 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0025,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) true gPQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0025_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPRS | sPRS
  · exact completeX0029 p hP hQ hs sPRS
  · exact completeX0026 p hP hQ hs sPRS

private theorem completeX0030 (p : Placement a h b c e f X .right)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0024)
    (gPQS : OrientHolds false (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0030 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0030,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) false gPQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0030_checked
  exact geometryX0030 p hs

private theorem completeX0024 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0023)
    (gPQR : OrientHolds true (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0024 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0024,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) true gPQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0024_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQS | sPQS
  · exact completeX0030 p hP hQ hs sPQS
  · exact completeX0025 p hP hQ hs sPQS

private theorem completeX0032 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0031)
    (gPQS : OrientHolds true (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0032 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0032,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) true gPQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0032_checked
  exact geometryX0032 p hP hQ hs

private theorem completeX0034 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0033)
    (gPRS : OrientHolds true (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0034 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0034,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) true gPRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0034_checked
  exact geometryX0034 p hP hQ hs

private theorem completeX0035 (p : Placement a h b c e f X .right)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0033)
    (gPRS : OrientHolds false (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0035 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0035,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) false gPRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0035_checked
  exact geometryX0035 p hs

private theorem completeX0033 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0031)
    (gPQS : OrientHolds false (Bracket.eval W (6,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0033 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0033,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,9) false gPQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0033_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPRS | sPRS
  · exact completeX0035 p hP hQ hs sPRS
  · exact completeX0034 p hP hQ hs sPRS

private theorem completeX0031 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0023)
    (gPQR : OrientHolds false (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0031 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0031,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) false gPQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0031_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQS | sPQS
  · exact completeX0033 p hP hQ hs sPQS
  · exact completeX0032 p hP hQ hs sPQS

private theorem completeX0023 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0006)
    (gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0023 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0023,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) true gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0023_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQR | sPQR
  · exact completeX0031 p hP hQ hs sPQR
  · exact completeX0024 p hP hQ hs sPQR

private theorem completeX0036 (_p : Placement a h b c e f X .right)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0006)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (3,8,9)) from
    Bracket.read_sound past conflictX0036
  exact (not_lt_of_ge h.le) gCRS

private theorem completeX0037 (_p : Placement a h b c e f X .right)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0006)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (3,8,9)) from
    Bracket.read_sound past conflictX0037
  exact (not_lt_of_ge h.le) gCRS

private theorem completeX0038 (_p : Placement a h b c e f X .right)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0006)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (3,8,9)) from
    Bracket.read_sound past conflictX0038
  exact (not_lt_of_ge h.le) gCRS

private theorem completeX0006 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .right true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0006 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0006,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0006_checked
  rcases lt_or_gt_of_ne (p.noncollinear 1 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sHRS | sHRS
  · rcases lt_or_gt_of_ne (p.noncollinear 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCRS | sCRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact p.not_upper_uniform false sHRS sCRS sERS sFRS
        · exact completeX0007 p hP hQ hs sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0008 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0013 p hP hQ hs sHRS sCRS sERS sFRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0018 p hP hQ hs sHRS sCRS sERS sFRS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            false sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0019 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0020 p hP hQ hs sHRS sCRS sERS sFRS
  · rcases lt_or_gt_of_ne (p.noncollinear 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCRS | sCRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0021 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0022 p hP hQ hs sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true sHRS sCRS sERS sFRS
        · exact completeX0023 p hP hQ hs sHRS sCRS sERS sFRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0036 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0037 p hP hQ hs sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0038 p hP hQ hs sHRS sCRS sERS sFRS
        · exact p.not_upper_uniform true sHRS sCRS sERS sFRS

private theorem completeX0039 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .right true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0039 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0039,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0039_checked
  exact geometryX0039 p hP hQ hs

private theorem completeX0041 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .left false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0041 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0041,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0041_checked
  exact geometryX0041 p hP hQ hs

private theorem completeX0040 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .left false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0040 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0040,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0040_checked
  exact geometryX0040 p hP hQ hs

private theorem completeX0043 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .left false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0043 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0043,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0043_checked
  exact geometryX0043 p hP hQ hs

private theorem completeX0042 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .left false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0042 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0042,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0042_checked
  exact geometryX0042 p hP hQ hs

private theorem completeX0044 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .left true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0044 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0044,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0044_checked
  exact geometryX0044 p hP hQ hs

private theorem completeX0045 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .left true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0045 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0045,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0045_checked
  exact geometryX0045 p hP hQ hs

private theorem completeX0047 (_p : Placement a h b c e f X .left)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0046)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (1,8,9)) from
    Bracket.read_sound past conflictX0047
  exact (not_lt_of_ge gHRS.le) h

private theorem completeX0048 (_p : Placement a h b c e f X .left)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0046)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (1,8,9)) from
    Bracket.read_sound past conflictX0048
  exact (not_lt_of_ge gHRS.le) h

private theorem completeX0049 (_p : Placement a h b c e f X .left)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0046)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (1,8,9)) from
    Bracket.read_sound past conflictX0049
  exact (not_lt_of_ge gHRS.le) h

private theorem completeX0050 (_p : Placement a h b c e f X .left)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0046)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (1,8,9)) from
    Bracket.read_sound past conflictX0050
  exact (not_lt_of_ge gHRS.le) h

private theorem completeX0051 (_p : Placement a h b c e f X .left)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0046)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (1,8,9)) from
    Bracket.read_sound past conflictX0051
  exact (not_lt_of_ge gHRS.le) h

private theorem completeX0052 (_p : Placement a h b c e f X .left)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0046)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (_gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds true (Bracket.eval W (1,8,9)) from
    Bracket.read_sound past conflictX0052
  exact (not_lt_of_ge gHRS.le) h

private theorem completeX0056 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0055)
    (gQRS : OrientHolds true (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0056 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0056,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) true gQRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0056_checked
  exact geometryX0056 p hP hQ hs

private theorem completeX0057 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0055)
    (gQRS : OrientHolds false (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0057 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0057,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) false gQRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0057_checked
  exact geometryX0057 p hP hQ hs

private theorem completeX0055 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0054)
    (gPRS : OrientHolds true (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0055 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0055,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) true gPRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0055_checked
  rcases lt_or_gt_of_ne (p.noncollinear 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sQRS | sQRS
  · exact completeX0057 p hP hQ hs sQRS
  · exact completeX0056 p hP hQ hs sQRS

private theorem completeX0058 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0054)
    (gPRS : OrientHolds false (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0058 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0058,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) false gPRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0058_checked
  exact geometryX0058 p hP hQ hs

private theorem completeX0054 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0053)
    (gPQR : OrientHolds true (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0054 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0054,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) true gPQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0054_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPRS | sPRS
  · exact completeX0058 p hP hQ hs sPRS
  · exact completeX0055 p hP hQ hs sPRS

private theorem completeX0059 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0053)
    (gPQR : OrientHolds false (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0059 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0059,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) false gPQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0059_checked
  exact geometryX0059 p hP hQ hs

private theorem completeX0053 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0046)
    (gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0053 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0053,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) true gHRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0053_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQR | sPQR
  · exact completeX0059 p hP hQ hs sPQR
  · exact completeX0054 p hP hQ hs sPQR

private theorem completeX0060 (_p : Placement a h b c e f X .left)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0046)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (5,8,9)) from
    Bracket.read_sound past conflictX0060
  exact (not_lt_of_ge h.le) gFRS

private theorem completeX0061 (_p : Placement a h b c e f X .left)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0046)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (5,8,9)) from
    Bracket.read_sound past conflictX0061
  exact (not_lt_of_ge h.le) gFRS

private theorem completeX0066 (p : Placement a h b c e f X .left)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0065)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0066 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0066,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0066_checked
  exact geometryX0066 p hs

private theorem completeX0067 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0065)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0067 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0067,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0067_checked
  exact geometryX0067 p hP hQ hs

private theorem completeX0068 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0065)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0068 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0068,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0068_checked
  exact geometryX0068 p hP hQ hs

private theorem completeX0070 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0069)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0070 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0070,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0070_checked
  exact geometryX0070 p hP hQ hs

private theorem completeX0071 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0069)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0071 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0071,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0071_checked
  exact geometryX0071 p hP hQ hs

private theorem completeX0072 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0069)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0072 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0072,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0072_checked
  exact geometryX0072 p hP hQ hs

private theorem completeX0073 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0069)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0073 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0073,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0073_checked
  exact geometryX0073 p hP hQ hs

private theorem completeX0074 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0069)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0074 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0074,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0074_checked
  exact geometryX0074 p hP hQ hs

private theorem completeX0075 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0069)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0075 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0075,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0075_checked
  exact geometryX0075 p hP hQ hs

private theorem completeX0076 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0069)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds true (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0076 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0076,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) true gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0076_checked
  exact geometryX0076 p hP hQ hs

private theorem completeX0077 (p : Placement a h b c e f X .left)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0069)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0077 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0077,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0077_checked
  exact geometryX0077 p hs

private theorem completeX0078 (p : Placement a h b c e f X .left)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0069)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0078 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0078,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0078_checked
  exact geometryX0078 p hs

private theorem completeX0069 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0065)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds true (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0069 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0069,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) true gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0069_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeX0078 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeX0077 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sAQR sEQR sFQR
        · exact completeX0076 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact completeX0075 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeX0074 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact completeX0073 p hP hQ hs sAQR sBQR sEQR sFQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeX0072 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeX0071 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact completeX0070 p hP hQ hs sAQR sBQR sEQR sFQR

private theorem completeX0080 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0079)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0080 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0080,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0080_checked
  exact geometryX0080 p hP hQ hs

private theorem completeX0081 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0079)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0081 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0081,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0081_checked
  exact geometryX0081 p hP hQ hs

private theorem completeX0082 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0079)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0082 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0082,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0082_checked
  exact geometryX0082 p hP hQ hs

private theorem completeX0083 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0079)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0083 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0083,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0083_checked
  exact geometryX0083 p hP hQ hs

private theorem completeX0084 (p : Placement a h b c e f X .left)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0079)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0084 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0084,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0084_checked
  exact geometryX0084 p hs

private theorem completeX0085 (p : Placement a h b c e f X .left)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0079)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0085 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0085,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0085_checked
  exact geometryX0085 p hs

private theorem completeX0079 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0065)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0079 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0079,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0079_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeX0085 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeX0084 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact completeX0083 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeX0082 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeX0081 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeX0080 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR

private theorem completeX0086 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0065)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0086 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0086,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0086_checked
  exact geometryX0086 p hP hQ hs

private theorem completeX0065 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0064)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0065 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0065,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0065_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeX0086 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeX0079 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sAPR sEPR sFPR
        · exact completeX0069 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact completeX0068 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeX0067 p hP hQ hs sAPR sBPR sEPR sFPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) sBPR sEPR sFPR
        · exact completeX0066 p hP hQ hs sAPR sBPR sEPR sFPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel)) sEPR sFPR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)).le) sBPR

private theorem completeX0087 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0064)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0087 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0087,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0087_checked
  exact geometryX0087 p hP hQ hs

private theorem completeX0064 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0063)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0064 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0064,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0064_checked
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
        · exact completeX0087 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeX0065 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS

private theorem completeX0088 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0063)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0088 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0088,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0088_checked
  exact geometryX0088 p hP hQ hs

private theorem completeX0063 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0062)
    (gPQR : OrientHolds true (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0063 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0063,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) true gPQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0063_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeX0088 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sFPS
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
        · exact completeX0064 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sFPS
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

private theorem completeX0089 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0062)
    (gPQR : OrientHolds false (Bracket.eval W (6,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0089 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0089,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,7,8) false gPQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0089_checked
  exact geometryX0089 p hP hQ hs

private theorem completeX0062 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0046)
    (gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0062 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0062,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) true gHRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0062_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPQR | sPQR
  · exact completeX0089 p hP hQ hs sPQR
  · exact completeX0063 p hP hQ hs sPQR

private theorem completeX0090 (_p : Placement a h b c e f X .left)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0046)
    (_gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (_gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (_gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have h := show OrientHolds false (Bracket.eval W (5,8,9)) from
    Bracket.read_sound past conflictX0090
  exact (not_lt_of_ge h.le) gFRS

private theorem completeX0094 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0093)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0094 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0094,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0094_checked
  exact geometryX0094 p hP hQ hs

private theorem completeX0095 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0093)
    (gAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0095 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0095,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) true gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0095_checked
  exact geometryX0095 p hP hQ hs

private theorem completeX0097 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0096)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0097 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0097,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0097_checked
  exact geometryX0097 p hP hQ hs

private theorem completeX0098 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0096)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds true (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0098 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0098,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) true gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0098_checked
  exact geometryX0098 p hP hQ hs

private theorem completeX0099 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0096)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0099 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0099,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0099_checked
  exact geometryX0099 p hP hQ hs

private theorem completeX0100 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0096)
    (gAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0100 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0100,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) true gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0100_checked
  exact geometryX0100 p hP hQ hs

private theorem completeX0101 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0096)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0101 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0101,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) true gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0101_checked
  exact geometryX0101 p hP hQ hs

private theorem completeX0102 (p : Placement a h b c e f X .left)
    (_hP : InLowerSupportCell a h b c (X 0) .I)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0096)
    (gAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (gBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (gEQR : OrientHolds false (Bracket.eval W (4,7,8)))
    (gFQR : OrientHolds false (Bracket.eval W (5,7,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0102 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0102,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,8) false gAQR, Bracket.fact_intro (2,7,8) false gBQR, Bracket.fact_intro (4,7,8) false gEQR, Bracket.fact_intro (5,7,8) false gFQR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0102_checked
  exact geometryX0102 p hs

private theorem completeX0096 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0093)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0096 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0096,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) true gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0096_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAQR | sAQR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBQR | sBQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeX0102 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeX0101 p hP hQ hs sAQR sBQR sEQR sFQR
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
        · exact completeX0100 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeX0099 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) sBQR sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQR | sEQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact completeX0098 p hP hQ hs sAQR sBQR sEQR sFQR
        · exact completeX0097 p hP hQ hs sAQR sBQR sEQR sFQR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQR | sFQR
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel)) sEQR sFQR
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)).le) sEQR

private theorem completeX0103 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0093)
    (gAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (gBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (gEPR : OrientHolds false (Bracket.eval W (4,6,8)))
    (gFPR : OrientHolds false (Bracket.eval W (5,6,8)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0103 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0103,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,8) false gAPR, Bracket.fact_intro (2,6,8) false gBPR, Bracket.fact_intro (4,6,8) false gEPR, Bracket.fact_intro (5,6,8) false gFPR]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0103_checked
  exact geometryX0103 p hP hQ hs

private theorem completeX0093 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0092)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0093 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0093,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) true gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0093_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPR | sAPR
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPR | sBPR
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPR | sEPR
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPR | sFPR
        · exact completeX0103 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeX0096 p hP hQ hs sAPR sBPR sEPR sFPR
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
        · exact completeX0095 p hP hQ hs sAPR sBPR sEPR sFPR
        · exact completeX0094 p hP hQ hs sAPR sBPR sEPR sFPR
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

private theorem completeX0104 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0092)
    (gAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (gBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (gEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (gFQS : OrientHolds false (Bracket.eval W (5,7,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0104 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0104,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,7,9) true gAQS, Bracket.fact_intro (2,7,9) false gBQS, Bracket.fact_intro (4,7,9) false gEQS, Bracket.fact_intro (5,7,9) false gFQS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0104_checked
  exact geometryX0104 p hP hQ hs

private theorem completeX0092 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0091)
    (gAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0092 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0092,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) true gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0092_checked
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
        · exact completeX0104 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEQS | sEQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact completeX0093 p hP hQ hs sAQS sBQS sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (5,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sFQS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFQS | sFQS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel)) sEQS sFQS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)).le) sEQS

private theorem completeX0105 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0091)
    (gAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (gBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (gEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (gFPS : OrientHolds false (Bracket.eval W (5,6,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0105 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0105,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,9) false gAPS, Bracket.fact_intro (2,6,9) false gBPS, Bracket.fact_intro (4,6,9) false gEPS, Bracket.fact_intro (5,6,9) false gFPS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0105_checked
  exact geometryX0105 p hP hQ hs

private theorem completeX0091 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0046)
    (gHRS : OrientHolds true (Bracket.eval W (1,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0091 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0091,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) true gHRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0091_checked
  rcases lt_or_gt_of_ne (p.noncollinear 0 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sAPS | sAPS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBPS | sBPS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPS | sEPS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPS | sFPS
        · exact completeX0105 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sFPS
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
        · exact completeX0092 p hP hQ hs sAPS sBPS sEPS sFPS
        · exact (not_lt_of_ge (show OrientHolds false (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel)).le) sFPS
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

private theorem completeX0046 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .left true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0046 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0046,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0046_checked
  rcases lt_or_gt_of_ne (p.noncollinear 1 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sHRS | sHRS
  · rcases lt_or_gt_of_ne (p.noncollinear 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCRS | sCRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact p.not_upper_uniform false sHRS sCRS sERS sFRS
        · exact completeX0047 p hP hQ hs sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0048 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0049 p hP hQ hs sHRS sCRS sERS sFRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0050 p hP hQ hs sHRS sCRS sERS sFRS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            false sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0051 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0052 p hP hQ hs sHRS sCRS sERS sFRS
  · rcases lt_or_gt_of_ne (p.noncollinear 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCRS | sCRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0053 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0060 p hP hQ hs sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact no_alternation
            (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
            true sHRS sCRS sERS sFRS
        · exact completeX0061 p hP hQ hs sHRS sCRS sERS sFRS
    · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0062 p hP hQ hs sHRS sCRS sERS sFRS
        · exact completeX0090 p hP hQ hs sHRS sCRS sERS sFRS
      · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
        · exact completeX0091 p hP hQ hs sHRS sCRS sERS sFRS
        · exact p.not_upper_uniform true sHRS sCRS sERS sFRS

private theorem completeX0106 (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .left true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0106 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0106,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := replay_sound p.noncollinear hall traceX0106_checked
  exact geometryX0106 p hP hQ hs

theorem rootsIRcentral (p : Placement a h b c e f X .right)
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
      · exact completeX0000 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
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
      · exact completeX0001 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
          false sh sa sEPQ sFPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeX0002 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact completeX0003 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ

theorem rootsIRmixed (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    : False := by
  obtain ⟨sh,sb⟩ := p.mixed_line_ends hP hQ
  have sa := p.mixed_left_negative hP hQ
  have hs := startingSigns_hold (mixed := true) p hP hQ
  rcases lt_or_gt_of_ne (p.noncollinear 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCPQ | sCPQ
  · rcases lt_or_gt_of_ne (p.noncollinear 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPQ | sEPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeX0004 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact completeX0005 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
          true sh sa sEPQ sFPQ
      · exact completeX0006 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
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
      · exact completeX0039 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ

theorem rootsILcentral (p : Placement a h b c e f X .left)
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
      · exact completeX0041 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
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
      · exact completeX0040 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
          false sh sa sEPQ sFPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeX0043 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact completeX0042 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ

theorem rootsILmixed (p : Placement a h b c e f X .left)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    : False := by
  obtain ⟨sh,sb⟩ := p.mixed_line_ends hP hQ
  have sa := p.mixed_left_negative hP hQ
  have hs := startingSigns_hold (mixed := true) p hP hQ
  rcases lt_or_gt_of_ne (p.noncollinear 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCPQ | sCPQ
  · rcases lt_or_gt_of_ne (p.noncollinear 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPQ | sEPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeX0044 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact completeX0045 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
          true sh sa sEPQ sFPQ
      · exact completeX0046 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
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
      · exact completeX0106 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ

end

end Heilbronn.Ten.SixBoundary.TwoLowerSide
