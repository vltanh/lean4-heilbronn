module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.LowerLines
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.GeometryRows01
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.GeometryRows02
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.GeometryRows03
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.GeometryRows04
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.GeometryRows05
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.GeometryRows06

/-! Exhaustive replay of the lower-line roots, upper words and cross words. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Cover SignTrace TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

section

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => vertices a h b c e f X

private theorem completeX0035 (p : Placement a h b c e f X .rightTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .rightTop false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0035 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0035,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0035_checked
  exact geometryX0035 p hP hQ hs

private theorem completeX0042 (p : Placement a h b c e f X .rightTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .rightTop false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0042 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0042,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0042_checked
  exact geometryX0042 p hP hQ hs

private theorem completeX0043 (p : Placement a h b c e f X .rightTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .rightTop false))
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
  have hs := applyTrace_sound hall traceX0043_checked
  exact geometryX0043 p hP hQ hs

private theorem completeX0044 (p : Placement a h b c e f X .rightTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .rightTop false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0044 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0044,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0044_checked
  exact geometryX0044 p hP hQ hs

private theorem completeX0045 (p : Placement a h b c e f X .rightTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .rightTop true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0045 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0045,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0045_checked
  exact geometryX0045 p hP hQ hs

private theorem completeX0046 (p : Placement a h b c e f X .rightTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .rightTop true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0046 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0046,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0046_checked
  exact geometryX0046 p hP hQ hs

private theorem completeX0047 (p : Placement a h b c e f X .rightTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .rightTop true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0047 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0047,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0047_checked
  exact geometryX0047 p hP hQ hs

private theorem completeX0048 (p : Placement a h b c e f X .rightTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .rightTop true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0048 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0048,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0048_checked
  exact geometryX0048 p hP hQ hs

private theorem completeX0049 (p : Placement a h b c e f X .leftTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .leftTop false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0049 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0049,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0049_checked
  exact geometryX0049 p hP hQ hs

private theorem completeX0050 (p : Placement a h b c e f X .leftTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .leftTop false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0050 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0050,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0050_checked
  exact geometryX0050 p hP hQ hs

private theorem completeX0051 (p : Placement a h b c e f X .leftTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .leftTop false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0051 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0051,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0051_checked
  exact geometryX0051 p hP hQ hs

private theorem completeX0052 (p : Placement a h b c e f X .leftTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .leftTop false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0052 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0052,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0052_checked
  exact geometryX0052 p hP hQ hs

private theorem completeX0053 (p : Placement a h b c e f X .leftTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .leftTop true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0053 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0053,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0053_checked
  exact geometryX0053 p hP hQ hs

private theorem completeX0054 (p : Placement a h b c e f X .leftTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .leftTop true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0054 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0054,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0054_checked
  exact geometryX0054 p hP hQ hs

private theorem completeX0055 (p : Placement a h b c e f X .leftTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .leftTop true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0055 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0055,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0055_checked
  exact geometryX0055 p hP hQ hs

private theorem completeX0057 (p : Placement a h b c e f X .leftTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .leftTop true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0057 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0057,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0057_checked
  exact geometryX0057 p hP hQ hs

private theorem completeX0056 (p : Placement a h b c e f X .rightLeft)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .rightLeft false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0056 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0056,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0056_checked
  exact geometryX0056 p hP hQ hs

private theorem completeX0058 (p : Placement a h b c e f X .rightLeft)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .rightLeft false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0058 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0058,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0058_checked
  exact geometryX0058 p hP hQ hs

private theorem completeX0059 (p : Placement a h b c e f X .rightLeft)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .rightLeft false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0059 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0059,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0059_checked
  exact geometryX0059 p hP hQ hs

private theorem completeX0060 (p : Placement a h b c e f X .rightLeft)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .rightLeft false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0060 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0060,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0060_checked
  exact geometryX0060 p hP hQ hs

private theorem completeX0062 (p : Placement a h b c e f X .rightLeft)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .rightLeft true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0062 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0062,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0062_checked
  exact geometryX0062 p hP hQ hs

private theorem completeX0061 (p : Placement a h b c e f X .rightLeft)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .rightLeft true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0061 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0061,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0061_checked
  exact geometryX0061 p hP hQ hs

private theorem completeX0064 (p : Placement a h b c e f X .rightLeft)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .rightLeft true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0064 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0064,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0064_checked
  exact geometryX0064 p hP hQ hs

private theorem completeX0063 (p : Placement a h b c e f X .rightLeft)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .rightLeft true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0063 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0063,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ]
    · exact past q hold
  have hs := applyTrace_sound hall traceX0063_checked
  exact geometryX0063 p hP hQ hs

theorem rootsRTcentral (p : Placement a h b c e f X .rightTop)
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
      · exact completeX0035 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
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
      · exact completeX0042 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
          false sh sa sEPQ sFPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeX0043 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact completeX0044 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ

theorem rootsRTmixed (p : Placement a h b c e f X .rightTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    : False := by
  obtain ⟨sh,sb⟩ := p.lower.mixed_line_ends hP hQ
  have sa := p.lower.mixed_left_negative hP hQ
  have hs := startingSigns_hold (mixed := true) p hP hQ
  rcases lt_or_gt_of_ne (p.noncollinear 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCPQ | sCPQ
  · rcases lt_or_gt_of_ne (p.noncollinear 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPQ | sEPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeX0045 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact completeX0046 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
          true sh sa sEPQ sFPQ
      · exact completeX0047 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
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
      · exact completeX0048 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ

theorem rootsLTcentral (p : Placement a h b c e f X .leftTop)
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
      · exact completeX0049 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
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
      · exact completeX0050 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
          false sh sa sEPQ sFPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeX0051 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact completeX0052 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ

theorem rootsLTmixed (p : Placement a h b c e f X .leftTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    : False := by
  obtain ⟨sh,sb⟩ := p.lower.mixed_line_ends hP hQ
  have sa := p.lower.mixed_left_negative hP hQ
  have hs := startingSigns_hold (mixed := true) p hP hQ
  rcases lt_or_gt_of_ne (p.noncollinear 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCPQ | sCPQ
  · rcases lt_or_gt_of_ne (p.noncollinear 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPQ | sEPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeX0053 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact completeX0054 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
          true sh sa sEPQ sFPQ
      · exact completeX0055 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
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
      · exact completeX0057 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ

theorem rootsRLcentral (p : Placement a h b c e f X .rightLeft)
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
      · exact completeX0056 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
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
      · exact completeX0058 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
          false sh sa sEPQ sFPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeX0059 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact completeX0060 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ

theorem rootsRLmixed (p : Placement a h b c e f X .rightLeft)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    : False := by
  obtain ⟨sh,sb⟩ := p.lower.mixed_line_ends hP hQ
  have sa := p.lower.mixed_left_negative hP hQ
  have hs := startingSigns_hold (mixed := true) p hP hQ
  rcases lt_or_gt_of_ne (p.noncollinear 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCPQ | sCPQ
  · rcases lt_or_gt_of_ne (p.noncollinear 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPQ | sEPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeX0062 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact completeX0061 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
          true sh sa sEPQ sFPQ
      · exact completeX0064 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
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
      · exact completeX0063 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ

end

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
