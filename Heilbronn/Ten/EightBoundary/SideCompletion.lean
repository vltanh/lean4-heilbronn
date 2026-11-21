module

public import Heilbronn.Ten.EightBoundary.Tables.SideContainedGeometry
public import Heilbronn.Ten.EightBoundary.Tables.SideOutsideGeometry.DoubleLeftCoverage
public import Heilbronn.Ten.EightBoundary.Tables.SideOutsideGeometry.TopAdjacentCoverage

/-!
# The same-side 4/4 placement reduction

After the two contained quadrilaterals are excluded, a half-turn and
interchange of the interior points leave the double-left and top-adjacent
placements. The double-left exclusion is used before the top-adjacent
one, as in N8_SIDE_OUTSIDE.md, §1.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary

open Heilbronn.Nine.RadialCatalogue
open Tables

/-- Exclusion of the representative with the first point on the corner
side of both AF and CH. -/
def DoubleLeftExclusion : Prop :=
  ∀ {a b c d e f g h : ℝ} {O P : Point},
    EightAnchors a b c d e f g h → InOpenSquare O → InOpenSquare P →
    93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P) →
    lineWord (octagon a b c d e f g h) O P = LineClass.sideFour.word →
    0 < sarea (0, a) (f, 1) O → 0 < sarea (c, 0) (0, h) O → False

/-- Exclusion of the representative with the two points in adjacent
upper virtual corner triangles, after the double-left exclusion. -/
def TopAdjacentExclusion : Prop :=
  ∀ {a b c d e f g h : ℝ} {O P : Point},
    EightAnchors a b c d e f g h → InOpenSquare O → InOpenSquare P →
    93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P) →
    lineWord (octagon a b c d e f g h) O P = LineClass.sideFour.word →
    0 < sarea (0, a) (f, 1) O → sarea (c, 0) (0, h) O < 0 →
    sarea (1, d) (g, 1) P < 0 → 0 < sarea (b, 0) (1, e) P →
    sarea (b, 0) (0, h) O < 0 → False

section Reduction

variable {a b c d e f g h : ℝ} {O P : Point}
local notation "V" => octagon a b c d e f g h
local notation "Q" => eightConfig a b c d e f g h O P

private theorem halfTurn_tests (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O)
    (hP : InOpenSquare P) (hmin : 93 / 2000 ≤ minTriangleArea Q)
    (hline : lineWord V O P = LineClass.sideFour.word) :
    ∃ (a' b' c' d' e' f' g' h' : ℝ) (O' P' : Point),
      EightAnchors a' b' c' d' e' f' g' h' ∧ InOpenSquare O' ∧ InOpenSquare P' ∧
      93 / 2000 ≤ minTriangleArea (eightConfig a' b' c' d' e' f' g' h' O' P') ∧
      lineWord (octagon a' b' c' d' e' f' g' h') O' P' = LineClass.sideFour.word ∧
      sarea (0, a') (f', 1) O' = -sarea (V 1) (V 4) P ∧
      sarea (c', 0) (0, h') O' = -sarea (V 3) (V 6) P := by
  obtain ⟨a', b', c', d', e', f', g', h', hA', hO', hP', hm', hw, hv⟩ :=
    sideFour_reorient false true 2 (by funext i; fin_cases i <;> decide) hA hO hP hmin hline
  let O' := (symOf false 2).apply P
  let P' := (symOf false 2).apply O
  let V' := octagon a' b' c' d' e' f' g' h'
  have sO (i j : Fin 8) : sarea (V' i) (V' j) O' =
      sarea (V (labelPerm false 2 i)) (V (labelPerm false 2 j)) P := by
    dsimp only [V', O']
    rw [hv i, hv j, symOf_sarea]
    simp
  refine ⟨a', b', c', d', e', f', g', h', O', P', hA', hO', hP', hm', hw, ?_, ?_⟩
  · change sarea (V' 0) (V' 5) O' = _
    rw [sO]
    exact sarea_swap₁₂ (V 1) (V 4) P
  · change sarea (V' 2) (V' 7) O' = _
    rw [sO]
    exact sarea_swap₁₂ (V 3) (V 6) P

private theorem outside_of_AFO_pos (left : DoubleLeftExclusion) (top : TopAdjacentExclusion)
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O)
    (hP : InOpenSquare P) (hmin : 93 / 2000 ≤ minTriangleArea Q)
    (hline : lineWord V O P = LineClass.sideFour.word) (hafo : 0 < sarea (V 0) (V 5) O) : False := by
  rcases lt_or_gt_of_ne (point_edge_ne_zero hmin (i := 2) (j := 7) (by decide)).1 with hcho | hcho
  · rcases lt_or_gt_of_ne (point_edge_ne_zero hmin (i := 3) (j := 6) (by decide)).2 with hdgp | hdgp
    · rcases lt_or_gt_of_ne (point_edge_ne_zero hmin (i := 1) (j := 4) (by decide)).2 with hbep | hbep
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, hA', hO', hP', hm', hw, eafo, echo⟩ :=
          halfTurn_tests hA hO hP hmin hline
        exact left hA' hO' hP' hm' hw (by rw [eafo]; exact neg_pos.mpr hbep)
          (by rw [echo]; exact neg_pos.mpr hdgp)
      · have hbho : sarea (V 1) (V 7) O < 0 := by
          rcases lt_or_gt_of_ne (point_edge_ne_zero hmin (i := 1) (j := 7) (by decide)).1 with h | h
          · exact h
          · exact ((above_CH_DH_of_BHO hA hO hmin h).2.1.not_gt hcho).elim
        exact top hA hO hP hmin hline hafo hcho hdgp hbep hbho
    · exact SideContained.excluded_cdgh hA hO hP hmin hline hcho hdgp
  · exact left hA hO hP hmin hline hafo hcho

/-- The whole same-side 4/4 case follows from its two outside placements. -/
theorem sideFour_excluded_of_outside (left : DoubleLeftExclusion) (top : TopAdjacentExclusion)
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O)
    (hP : InOpenSquare P) (hmin : 93 / 2000 ≤ minTriangleArea Q)
    (hline : lineWord V O P = LineClass.sideFour.word) : False := by
  rcases lt_or_gt_of_ne (point_edge_ne_zero hmin (i := 0) (j := 5) (by decide)).1 with hafo | hafo
  · rcases lt_or_gt_of_ne (point_edge_ne_zero hmin (i := 1) (j := 4) (by decide)).2 with hbep | hbep
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, hA', hO', hP', hm', hw, eafo, _⟩ :=
        halfTurn_tests hA hO hP hmin hline
      have h' := neg_pos.mpr hbep
      rw [← eafo] at h'
      exact outside_of_AFO_pos left top hA' hO' hP' hm' hw h'
    · exact SideContained.excluded_abef hA hO hP hmin hline hafo hbep
  · exact outside_of_AFO_pos left top hA hO hP hmin hline hafo

/-- All seventeen same-side 4/4 rows contradict the competitive threshold. -/
theorem sideFour_excluded (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O)
    (hP : InOpenSquare P) (hmin : 93 / 2000 ≤ minTriangleArea Q)
    (hline : lineWord V O P = LineClass.sideFour.word) : False :=
  sideFour_excluded_of_outside SideOutside.doubleLeft_excluded SideOutside.topAdjacent_excluded
    hA hO hP hmin hline

end Reduction

end Heilbronn.Ten.EightBoundary
