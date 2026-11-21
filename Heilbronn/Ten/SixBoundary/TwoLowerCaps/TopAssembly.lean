module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.LowerLines
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.TopRows01
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.TopRows02
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.TopRows03
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.TopRows04
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.TopRows05
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.TopRows06
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.TopRows07
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.TopRows08
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.TopClusters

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

theorem Placement.top_words (p : Placement a h b c e f X .topTop)
    (sh : OrientHolds false (Bracket.eval W (1,8,9))) :
    (OrientHolds true (Bracket.eval W (0,8,9)) ∧ OrientHolds true (Bracket.eval W (2,8,9)) ∧ OrientHolds true (Bracket.eval W (3,8,9)) ∧ OrientHolds true (Bracket.eval W (4,8,9)) ∧ OrientHolds false (Bracket.eval W (5,8,9))) ∨
    (OrientHolds false (Bracket.eval W (0,8,9)) ∧ OrientHolds true (Bracket.eval W (2,8,9)) ∧ OrientHolds true (Bracket.eval W (3,8,9)) ∧ OrientHolds true (Bracket.eval W (4,8,9)) ∧ OrientHolds false (Bracket.eval W (5,8,9))) ∨
    (OrientHolds false (Bracket.eval W (0,8,9)) ∧ OrientHolds false (Bracket.eval W (2,8,9)) ∧ OrientHolds true (Bracket.eval W (3,8,9)) ∧ OrientHolds true (Bracket.eval W (4,8,9)) ∧ OrientHolds false (Bracket.eval W (5,8,9))) ∨
    (OrientHolds false (Bracket.eval W (0,8,9)) ∧ OrientHolds false (Bracket.eval W (2,8,9)) ∧ OrientHolds false (Bracket.eval W (3,8,9)) ∧ OrientHolds true (Bracket.eval W (4,8,9)) ∧ OrientHolds false (Bracket.eval W (5,8,9))) ∨
    (OrientHolds false (Bracket.eval W (0,8,9)) ∧ OrientHolds false (Bracket.eval W (2,8,9)) ∧ OrientHolds false (Bracket.eval W (3,8,9)) ∧ OrientHolds false (Bracket.eval W (4,8,9)) ∧ OrientHolds true (Bracket.eval W (5,8,9))) := by
  have hs : AllHold (SFact.Holds W) anchorSigns := anchorSigns_hold p.lower.anchors
  have hp := p.separates
  change Bracket.eval W (4,8,9) * Bracket.eval W (5,8,9) < 0 at hp
  rcases lt_or_gt_of_ne (p.noncollinear 0 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sARS | sARS
  · rcases lt_or_gt_of_ne (p.noncollinear 2 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBRS | sBRS
    · rcases lt_or_gt_of_ne (p.noncollinear 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCRS | sCRS
      · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
        · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
          · exact ((not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos sERS.le sFRS.le)) hp).elim
          · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨sARS,sBRS,sCRS,sERS,sFRS⟩))))
        · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨sARS,sBRS,sCRS,sERS,sFRS⟩)))
          · exact ((not_lt_of_ge (mul_nonneg sERS.le sFRS.le)) hp).elim
      · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
        · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
          · exact ((not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos sERS.le sFRS.le)) hp).elim
          · exfalso
            exact no_alternation
              (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (3,4,5)) from Bracket.read_sound hs (by decide +kernel))
              false sh sCRS sERS sFRS
        · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
          · exact Or.inr (Or.inr (Or.inl ⟨sARS,sBRS,sCRS,sERS,sFRS⟩))
          · exact ((not_lt_of_ge (mul_nonneg sERS.le sFRS.le)) hp).elim
    · rcases lt_or_gt_of_ne (p.noncollinear 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCRS | sCRS
      · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
        · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
          · exact ((not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos sERS.le sFRS.le)) hp).elim
          · exfalso
            exact no_alternation
              (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,3,5)) from Bracket.read_sound hs (by decide +kernel))
              false sh sBRS sCRS sFRS
        · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
          · exfalso
            exact no_alternation
              (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,3,4)) from Bracket.read_sound hs (by decide +kernel))
              false sh sBRS sCRS sERS
          · exact ((not_lt_of_ge (mul_nonneg sERS.le sFRS.le)) hp).elim
      · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
        · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
          · exact ((not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos sERS.le sFRS.le)) hp).elim
          · exfalso
            exact no_alternation
              (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel))
              false sh sBRS sERS sFRS
        · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
          · exact Or.inr (Or.inl ⟨sARS,sBRS,sCRS,sERS,sFRS⟩)
          · exact ((not_lt_of_ge (mul_nonneg sERS.le sFRS.le)) hp).elim
  · rcases lt_or_gt_of_ne (p.noncollinear 2 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sBRS | sBRS
    · rcases lt_or_gt_of_ne (p.noncollinear 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCRS | sCRS
      · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
        · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
          · exact ((not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos sERS.le sFRS.le)) hp).elim
          · exfalso
            exact no_alternation
              (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,5)) from Bracket.read_sound hs (by decide +kernel))
              false sh sARS sBRS sFRS
        · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
          · exfalso
            exact no_alternation
              (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,4)) from Bracket.read_sound hs (by decide +kernel))
              false sh sARS sBRS sERS
          · exact ((not_lt_of_ge (mul_nonneg sERS.le sFRS.le)) hp).elim
      · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
        · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
          · exact ((not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos sERS.le sFRS.le)) hp).elim
          · exfalso
            exact no_alternation
              (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
              false sh sARS sBRS sCRS
        · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
          · exfalso
            exact no_alternation
              (show OrientHolds true (Bracket.eval W (1,0,2)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,2,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
              false sh sARS sBRS sCRS
          · exact ((not_lt_of_ge (mul_nonneg sERS.le sFRS.le)) hp).elim
    · rcases lt_or_gt_of_ne (p.noncollinear 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCRS | sCRS
      · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
        · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
          · exact ((not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos sERS.le sFRS.le)) hp).elim
          · exfalso
            exact no_alternation
              (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,3,5)) from Bracket.read_sound hs (by decide +kernel))
              false sh sARS sCRS sFRS
        · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
          · exfalso
            exact no_alternation
              (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,3,4)) from Bracket.read_sound hs (by decide +kernel))
              false sh sARS sCRS sERS
          · exact ((not_lt_of_ge (mul_nonneg sERS.le sFRS.le)) hp).elim
      · rcases lt_or_gt_of_ne (p.noncollinear 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sERS | sERS
        · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
          · exact ((not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos sERS.le sFRS.le)) hp).elim
          · exfalso
            exact no_alternation
              (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
              false sh sARS sERS sFRS
        · rcases lt_or_gt_of_ne (p.noncollinear 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFRS | sFRS
          · exact Or.inl ⟨sARS,sBRS,sCRS,sERS,sFRS⟩
          · exact ((not_lt_of_ge (mul_nonneg sERS.le sFRS.le)) hp).elim

private theorem completeX0003 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0002)
    (gQRS : OrientHolds true (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0003 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0003,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) true gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0003_checked
  exact geometryX0003 p hP hQ hs

private theorem completeX0004 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0002)
    (gQRS : OrientHolds false (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0004 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0004,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) false gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0004_checked
  exact geometryX0004 p hP hQ hs

private theorem completeX0002 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0001)
    (gPRS : OrientHolds true (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0002 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0002,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) true gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0002_checked
  rcases lt_or_gt_of_ne (p.noncollinear 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sQRS | sQRS
  · exact completeX0004 p hP hQ hs sQRS
  · exact completeX0003 p hP hQ hs sQRS

private theorem completeX0005 (p : Placement a h b c e f X .topTop)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0001)
    (gPRS : OrientHolds false (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0005 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0005,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) false gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0005_checked
  exact geometryX0005 p.lower hs

private theorem completeX0001 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0000)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds true (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds true (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0001 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0001,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) true gARS, Bracket.fact_intro (2,8,9) true gBRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0001_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPRS | sPRS
  · exact completeX0005 p hP hQ hs sPRS
  · exact completeX0002 p hP hQ hs sPRS

private theorem completeX0006 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0000)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds true (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0006 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0006,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) true gBRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0006_checked
  exact geometryX0006 p hP hQ hs

private theorem completeX0009 (p : Placement a h b c e f X .topTop)
    (_hP : InLowerSupportCell a h b c (X 0) .II)
    (_hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0008)
    (gQRS : OrientHolds true (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0009 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0009,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) true gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0009_checked
  exact geometryX0009 p.lower hs

private theorem completeX0010 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0008)
    (gQRS : OrientHolds false (Bracket.eval W (7,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0010 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0010,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (7,8,9) false gQRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0010_checked
  exact geometryX0010 p hP hQ hs

private theorem completeX0008 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0007)
    (gPRS : OrientHolds true (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0008 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0008,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) true gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0008_checked
  rcases lt_or_gt_of_ne (p.noncollinear 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sQRS | sQRS
  · exact completeX0010 p hP hQ hs sQRS
  · exact completeX0009 p hP hQ hs sQRS

private theorem completeX0011 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0007)
    (gPRS : OrientHolds false (Bracket.eval W (6,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0011 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0011,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl
      exacts [Bracket.fact_intro (6,8,9) false gPRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0011_checked
  exact geometryX0011 p hP hQ hs

private theorem completeX0007 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0000)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds false (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0007 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0007,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) false gBRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0007_checked
  rcases lt_or_gt_of_ne (p.noncollinear 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sPRS | sPRS
  · exact completeX0011 p hP hQ hs sPRS
  · exact completeX0008 p hP hQ hs sPRS

private theorem completeX0012 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0000)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds false (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0012 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0012,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) false gBRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0012_checked
  exact geometryX0012 p hP hQ hs

private theorem completeX0013 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0000)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds false (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0013 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0013,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) false gBRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0013_checked
  exact geometryX0013 p hP hQ hs

private theorem completeX0000 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .topTop false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0000 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0000,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ, Bracket.fact_intro (1,8,9) false gHRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0000_checked
  rcases p.top_words gHRS with ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩
  · exact completeX0001 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0006 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0007 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0012 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0013 p hP hQ hs gHRS sa sb sc se sf

private theorem completeX0015 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0014)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds true (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds true (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0015 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0015,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) true gARS, Bracket.fact_intro (2,8,9) true gBRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0015_checked
  exact geometryX0015 p hP hQ hs

private theorem completeX0016 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0014)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds true (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0016 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0016,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) true gBRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0016_checked
  exact geometryX0016 p hP hQ hs

private theorem completeX0017 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0014)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds false (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0017 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0017,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) false gBRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0017_checked
  exact geometryX0017 p hP hQ hs

private theorem completeX0018 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0014)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds false (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0018 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0018,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) false gBRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0018_checked
  exact geometryX0018 p hP hQ hs

private theorem completeX0019 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0014)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds false (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0019 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0019,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) false gBRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0019_checked
  exact geometryX0019 p hP hQ hs

private theorem completeX0014 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .topTop false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0014 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0014,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ, Bracket.fact_intro (1,8,9) false gHRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0014_checked
  rcases p.top_words gHRS with ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩
  · exact completeX0015 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0016 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0017 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0018 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0019 p hP hQ hs gHRS sa sb sc se sf

private theorem completeX0020 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .topTop false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0020 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0020,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) false gFPQ, Bracket.fact_intro (1,8,9) false gHRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0020_checked
  exact geometryX0020 p hP hQ hs

private theorem completeX0021 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .topTop false))
    (gAPQ : OrientHolds true (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds true (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds false (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0021 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0021,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) true gAPQ, Bracket.fact_intro (2,6,7) true gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) false gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ, Bracket.fact_intro (1,8,9) false gHRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0021_checked
  exact geometryX0021 p hP hQ hs

private theorem completeX0022 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .topTop true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds false (Bracket.eval W (5,6,7)))
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0022 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0022,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) false gFPQ, Bracket.fact_intro (1,8,9) false gHRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0022_checked
  exact geometryX0022 p hP hQ hs

private theorem completeX0024 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0023)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds true (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds true (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0024 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0024,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) true gARS, Bracket.fact_intro (2,8,9) true gBRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0024_checked
  exact geometryX0024 p hP hQ hs

private theorem completeX0025 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0023)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds true (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0025 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0025,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) true gBRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0025_checked
  exact geometryX0025 p hP hQ hs

private theorem completeX0026 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0023)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds false (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0026 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0026,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) false gBRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0026_checked
  exact geometryX0026 p hP hQ hs

private theorem completeX0027 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0023)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds false (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0027 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0027,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) false gBRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0027_checked
  exact geometryX0027 p hP hQ hs

private theorem completeX0028 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0023)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds false (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0028 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0028,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) false gBRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0028_checked
  exact geometryX0028 p hP hQ hs

private theorem completeX0023 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .topTop true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds false (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0023 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0023,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) false gEPQ, Bracket.fact_intro (5,6,7) true gFPQ, Bracket.fact_intro (1,8,9) false gHRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0023_checked
  rcases p.top_words gHRS with ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩
  · exact completeX0024 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0025 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0026 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0027 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0028 p hP hQ hs gHRS sa sb sc se sf

private theorem completeX0030 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0029)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds true (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds true (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0030 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0030,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) true gARS, Bracket.fact_intro (2,8,9) true gBRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0030_checked
  exact geometryX0030 p hP hQ hs

private theorem completeX0031 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0029)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds true (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0031 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0031,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) true gBRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0031_checked
  exact geometryX0031 p hP hQ hs

private theorem completeX0032 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0029)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds false (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0032 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0032,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) false gBRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0032_checked
  exact geometryX0032 p hP hQ hs

private theorem completeX0033 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0029)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds false (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0033 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0033,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) false gBRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0033_checked
  exact geometryX0033 p hP hQ hs

private theorem completeX0034 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0029)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds false (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0034 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0034,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) false gBRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0034_checked
  exact geometryX0034 p hP hQ hs

private theorem completeX0029 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .topTop true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds false (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0029 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0029,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) false gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ, Bracket.fact_intro (1,8,9) false gHRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0029_checked
  rcases p.top_words gHRS with ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩
  · exact completeX0030 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0031 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0032 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0033 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0034 p hP hQ hs gHRS sa sb sc se sf

private theorem completeX0037 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0036)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds true (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds true (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0037 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0037,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) true gARS, Bracket.fact_intro (2,8,9) true gBRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0037_checked
  exact geometryX0037 p hP hQ hs

private theorem completeX0038 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0036)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds true (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0038 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0038,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) true gBRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0038_checked
  exact geometryX0038 p hP hQ hs

private theorem completeX0039 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0036)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds false (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds true (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0039 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0039,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) false gBRS, Bracket.fact_intro (3,8,9) true gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0039_checked
  exact geometryX0039 p hP hQ hs

private theorem completeX0040 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0036)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds false (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds true (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds false (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0040 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0040,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) false gBRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) true gERS, Bracket.fact_intro (5,8,9) false gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0040_checked
  exact geometryX0040 p hP hQ hs

private theorem completeX0041 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) signsX0036)
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    (gARS : OrientHolds false (Bracket.eval W (0,8,9)))
    (gBRS : OrientHolds false (Bracket.eval W (2,8,9)))
    (gCRS : OrientHolds false (Bracket.eval W (3,8,9)))
    (gERS : OrientHolds false (Bracket.eval W (4,8,9)))
    (gFRS : OrientHolds true (Bracket.eval W (5,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0041 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0041,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (1,8,9) false gHRS, Bracket.fact_intro (0,8,9) false gARS, Bracket.fact_intro (2,8,9) false gBRS, Bracket.fact_intro (3,8,9) false gCRS, Bracket.fact_intro (4,8,9) false gERS, Bracket.fact_intro (5,8,9) true gFRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0041_checked
  exact geometryX0041 p hP hQ hs

private theorem completeX0036 (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (past : AllHold (SFact.Holds W) (startingSigns .topTop true))
    (gAPQ : OrientHolds false (Bracket.eval W (0,6,7)))
    (gBPQ : OrientHolds false (Bracket.eval W (2,6,7)))
    (gCPQ : OrientHolds true (Bracket.eval W (3,6,7)))
    (gHPQ : OrientHolds true (Bracket.eval W (1,6,7)))
    (gEPQ : OrientHolds true (Bracket.eval W (4,6,7)))
    (gFPQ : OrientHolds true (Bracket.eval W (5,6,7)))
    (gHRS : OrientHolds false (Bracket.eval W (1,8,9)))
    : False := by
  have hall : AllHold (SFact.Holds W) initialX0036 := by
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · simp only [assumptionsX0036,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Bracket.fact_intro (0,6,7) false gAPQ, Bracket.fact_intro (2,6,7) false gBPQ, Bracket.fact_intro (3,6,7) true gCPQ, Bracket.fact_intro (1,6,7) true gHPQ, Bracket.fact_intro (4,6,7) true gEPQ, Bracket.fact_intro (5,6,7) true gFPQ, Bracket.fact_intro (1,8,9) false gHRS]
    · exact past q hold
  have hs := topReplay_sound p.noncollinear hall traceX0036_checked
  rcases p.top_words gHRS with ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩ | ⟨sa,sb,sc,se,sf⟩
  · exact completeX0037 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0038 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0039 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0040 p hP hQ hs gHRS sa sb sc se sf
  · exact completeX0041 p hP hQ hs gHRS sa sb sc se sf

theorem rootsTTcentral (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (sa : OrientHolds true (Bracket.eval W (0,6,7)))
    (sb : OrientHolds true (Bracket.eval W (2,6,7)))
    (sh : OrientHolds false (Bracket.eval W (1,6,7)))
    (ht : OrientHolds false (Bracket.eval W (1,8,9))) : False := by
  have hs := startingSigns_hold (mixed := false) p hP hQ
  rcases lt_or_gt_of_ne (p.noncollinear 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCPQ | sCPQ
  · rcases lt_or_gt_of_ne (p.noncollinear 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPQ | sEPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeX0000 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ ht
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
      · exact completeX0014 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ ht
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
          false sh sa sEPQ sFPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeX0020 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ ht
      · exact completeX0021 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ ht

theorem rootsTTmixed (p : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (ht : OrientHolds false (Bracket.eval W (1,8,9))) : False := by
  obtain ⟨sh,sb⟩ := p.lower.mixed_line_ends hP hQ
  have sa := p.lower.mixed_left_negative hP hQ
  have hs := startingSigns_hold (mixed := true) p hP hQ
  rcases lt_or_gt_of_ne (p.noncollinear 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCPQ | sCPQ
  · rcases lt_or_gt_of_ne (p.noncollinear 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPQ | sEPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeX0022 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ ht
      · exact completeX0023 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ ht
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
          true sh sa sEPQ sFPQ
      · exact completeX0029 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ ht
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
      · exact completeX0036 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ ht

end

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
