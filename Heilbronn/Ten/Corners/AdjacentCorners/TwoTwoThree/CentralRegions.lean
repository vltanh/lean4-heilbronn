module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.CentralGeometry

/-!
# The three-region subdivision at the selected central point
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Nine.TypeII Nine.CornerFamilies

/-- The regions along BPX, DPX and DXC. -/
inductive Region
  | bottom
  | left
  | top
  deriving DecidableEq

def InRegion (B P X Y : Point) : Region → Prop
  | .bottom => InTriangle Y B X P
  | .left => InTriangle Y ptD P X
  | .top => InTriangle Y ptD X ptC

/-- Affine line values strictly exceed a lower bound attained by at most two vertices. -/
theorem line_above_bound {U V A B C Z : Point} {q : ℝ} (hi : InTriangle Z A B C)
    (ha : q ≤ sarea U V A) (hb : q ≤ sarea U V B) (hc : q < sarea U V C) :
    q < sarea U V Z := by
  have e := line_identity U V A B C Z
  have f := sarea_add_sarea_add_sarea A B C Z
  have c := congrArg (fun w : ℝ => w * q) f
  by_contra! hn
  have hz := mul_le_mul_of_nonneg_left hn (inTri_pos hi).le
  have hA := mul_le_mul_of_nonneg_left ha hi.2.1.le
  have hB := mul_le_mul_of_nonneg_left hb hi.2.2.le
  have hC := mul_lt_mul_of_pos_left hc hi.1
  linarith only [e, c, hz, hA, hB, hC]

/-- All central points occur in one of the three actual fan triangles. -/
theorem central_region {P : Fin 10 → Point} {b l : ℝ} {p y : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R)
    (hy : y ∈ centralLabels b P) (G : CentralSigns b l (P (r j)) (P (r k)) (P p) (P (r x)) (P y)) :
    ∃ g : Region, InRegion (ptB b) (P p) (P (r x)) (P y) g := by
  let L := P p
  let X := P (r x)
  let Y := P y
  have n₁ := central_sarea_ne F S hy 6 7 (by decide)
  have n₂ := central_sarea_ne F S hy 0 7 (by decide)
  change sarea L X Y ≠ 0 at n₁
  change sarea ptD X Y ≠ 0 at n₂
  rcases n₁.lt_or_gt with h₁ | h₁
  · refine ⟨.bottom, G.bx, ?_, ?_⟩
    · rw [sarea_swap₁₂]; exact neg_pos.mpr h₁
    · rw [sarea_swap₁₂]; exact neg_pos.mpr G.bp
  · rcases n₂.lt_or_gt with h₂ | h₂
    · refine ⟨.left, G.dp, h₁, ?_⟩
      rw [sarea_swap₁₂]; exact neg_pos.mpr h₂
    · refine ⟨.top, h₂, ?_, G.inside.2.2⟩
      rw [sarea_swap₁₂]; exact neg_pos.mpr G.cx

/-- Negative DXY in the bottom fan follows by comparing the line at B, X and P. -/
theorem dxy_negative_in_bottom {P : Fin 10 → Point} {b l : ℝ} {p y : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R)
    (hg : InRegion (ptB b) (P p) (P (r x)) (P y) .bottom) :
    sarea ptD (P (r x)) (P y) < 0 := by
  let L := P p
  let X := P (r x)
  have e : sarea ptD (ptB b) X = X.1 - b + b * X.2 := by unfold ptD ptB sarea; ring
  have hB : sarea ptD X (ptB b) ≤ 0 := by
    rw [sarea_swap₂₃, e]
    linarith only [right_horizontal F x, mul_nonneg F.bottom_pos.le (F.square (r x)).2.2.1]
  have hP : sarea ptD X L < 0 := by
    rw [sarea_swap₂₃]
    exact neg_neg_of_pos (fixed_line_signs F S).1
  exact line_negative hg hB (sarea_self₂₃ _ _).le hP

/-- Strictly negative FXY would force each of X and Y above the other on the FP line. -/
theorem fxy_positive_in_bottom {P : Fin 10 → Point} {b l : ℝ} {p y : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R)
    (hy : y ∈ centralLabels b P) (G : CentralSigns b l (P (r j)) (P (r k)) (P p) (P (r x)) (P y))
    (hg : InRegion (ptB b) (P p) (P (r x)) (P y) .bottom) : 0 < sarea (P (r k)) (P (r x)) (P y) := by
  let B := ptB b
  let K := P (r k)
  let L := P p
  let X := P (r x)
  let Y := P y
  have n := central_sarea_ne F S hy 4 7 (by decide)
  change sarea K X Y ≠ 0 at n
  rcases n.lt_or_gt with hn | hp
  · have hX : InTriangle X B K Y := by
      refine ⟨(right_cell_II F S).2.2.1, ?_, ?_⟩
      · rw [sarea_swap₂₃]; exact neg_pos.mpr hn
      · rw [sarea_cycle X Y B, sarea_cycle B X Y]; exact G.bx
    have fpX := (core_placement F S).fpx
    have a : sarea K L Y < sarea K L X :=
      line_above_bound (U := K) (V := L) (inTri_rot (inTri_rot hX)) le_rfl
        (by rw [sarea_cycle B K L]; exact G.fp.le.trans (left_above_B_ray F S k).le)
        (by rw [sarea_self₁₃]; exact G.fp)
    have hB : sarea K L X < sarea K L B := by
      rw [sarea_cycle B K L]
      exact (lt_of_le_of_lt fpX (by norm_num)).trans (left_above_B_ray F S k)
    have c : sarea K L X < sarea K L Y :=
      line_above_bound (U := K) (V := L) (inTri_rot hg) le_rfl
        (by rw [sarea_self₂₃]; exact lt_of_le_of_lt fpX (by norm_num) |>.le) hB
    exact (lt_asymm a c).elim
  · exact hp

/-- The central point above CE is likewise above EX. -/
theorem central_above_EX_of_EC {P : Fin 10 → Point} {b l : ℝ} {p y : Fin 10} {r : Fin 3 → Fin 10}
    {x : Fin 3} (F : CaseData P b l p r)
    (h : 0 < sarea (ptE l) ptC (P y)) : 0 < sarea (ptE l) (P (r x)) (P y) := by
  have e : sarea (ptE l) (P (r x)) (P y) =
      (P (r x)).1 * sarea (ptE l) ptC (P y) - (P y).1 * sarea (ptE l) ptC (P (r x)) := by
    unfold ptE ptC sarea
    ring
  rw [e]
  exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (F.square y).1 (right_below_CE F x).le)
    (mul_pos (F.bottom_pos.trans (right_horizontal F x)) h))

/-- Convexity carries positive FXY back to HXY. -/
theorem central_hxy_of_fxy {P : Fin 10 → Point} {b l : ℝ} {p y : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R)
    (hy : y ∈ centralLabels b P) (G : CentralSigns b l (P (r j)) (P (r k)) (P p) (P (r x)) (P y))
    (h : 0 < sarea (P (r k)) (P (r x)) (P y)) : 0 < sarea (P (r j)) (P (r x)) (P y) := by
  have hn := central_sarea_ne F S hy 3 7 (by decide)
  change sarea (P (r j)) (P (r x)) (P y) ≠ 0 at hn
  rcases hn.lt_or_gt with hn | hp
  · exfalso
    have hull := anchors_convex F S
    apply no_alternating_line (U := P (r x)) (V := P y)
      (hull 2 3 4 (by decide) (by decide)) (hull 2 3 5 (by decide) (by decide))
      (hull 2 4 5 (by decide) (by decide)) (hull 3 4 5 (by decide) (by decide))
    · rw [sarea_cycle]; exact G.bx
    · rwa [sarea_cycle]
    · rwa [sarea_cycle]
    · rw [sarea_cycle]; exact G.cx
  · exact hp

/-- The bottom support ray from D lies below the top support ray. -/
theorem central_dhy_of_dfy {P : Fin 10 → Point} {b l : ℝ} {p y : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R)
    (h : 0 < sarea ptD (P (r k)) (P y)) : 0 < sarea ptD (P (r j)) (P y) := by
  let H := P (r j)
  let K := P (r k)
  let Y := P y
  have e : K.1 * sarea ptD H Y - H.1 * sarea ptD K Y = Y.1 * sarea ptD H K := by
    unfold ptD sarea
    ring
  have g := anchors_convex F S 0 3 4 (by decide) (by decide)
  change 0 < sarea ptD H K at g
  by_contra! hn
  linarith only [e, mul_nonneg (F.square y).1 g.le, mul_pos (F.bottom_pos.trans (right_horizontal F j)) h,
    mul_nonpos_of_nonneg_of_nonpos (F.square (r k)).1 hn]

/-- The region above DX forces the remaining two positive fan signs. -/
theorem top_region_signs {P : Fin 10 → Point} {b l : ℝ} {p y : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R)
    (hy : y ∈ centralLabels b P) (G : CentralSigns b l (P (r j)) (P (r k)) (P p) (P (r x)) (P y))
    (hg : InRegion (ptB b) (P p) (P (r x)) (P y) .top) :
    0 < sarea ptD (P (r k)) (P y) ∧ 0 < sarea (ptE l) (P (r x)) (P y) := by
  have core := core_placement F S
  have hull := anchors_convex F S
  refine ⟨line_positive hg (sarea_self₁₃ _ _).ge
    ((by norm_num : (0 : ℝ) ≤ 93 / 1000).trans core.dfx) (hull 0 4 5 (by decide) (by decide)), ?_⟩
  have n := central_sarea_ne F S hy 1 7 (by decide)
  change sarea (ptE l) (P (r x)) (P y) ≠ 0 at n
  rcases n.lt_or_gt with hn | hp
  · exfalso
    apply no_alternating_line (U := P (r x)) (V := P y)
      (hull 0 1 2 (by decide) (by decide)) (hull 0 1 5 (by decide) (by decide))
      (hull 0 2 5 (by decide) (by decide)) (hull 1 2 5 (by decide) (by decide))
    · rw [sarea_cycle]; exact hg.1
    · rwa [sarea_cycle]
    · rw [sarea_cycle]; exact G.bx
    · rw [sarea_cycle]; exact G.cx
  · exact hp

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
