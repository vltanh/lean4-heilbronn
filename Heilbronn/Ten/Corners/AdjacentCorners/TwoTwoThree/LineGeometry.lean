module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.AnchorHull

/-!
# The line through the left and right interior points
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)

/-- A right label is strictly below the top side. -/
theorem right_below_top {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (i : Fin 3) : (P (r i)).2 < 1 := by
  have h := right_ray_pos F i
  rw [right_area] at h
  by_contra! hn
  have h' := mul_le_mul_of_nonneg_left hn (show 0 ≤ 1 - b by linarith only [F.bottom_half])
  linarith only [h, h', (F.square (r i)).2.1]

/-- Strict left membership gives the exact DB line inequality. -/
theorem left_coordinates {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) : (P p).1 < b * (1 - (P p).2) := by
  classical
  have h : sarea ptD (ptB b) (P p) < 0 := (Finset.mem_filter.mp F.left_label).2
  have e : sarea ptD (ptB b) (P p) = (P p).1 - b * (1 - (P p).2) := by unfold ptD ptB sarea; ring
  rwa [e, sub_neg] at h

/-- The left point is below every ray from D to a right label. -/
theorem left_below_right_ray {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (i : Fin 3) : sarea ptD (P (r i)) (P p) < 0 := by
  let Q := P (r i)
  let L := P p
  have e : sarea ptD Q L = (1 - Q.2) * L.1 - Q.1 * (1 - L.2) := by unfold ptD sarea; ring
  rw [e]
  have ha := mul_le_mul_of_nonneg_right
    (show 1 - Q.2 ≤ 1 by linarith only [(F.square (r i)).2.2.1]) (F.square p).1
  have hb := mul_le_mul_of_nonneg_right (right_horizontal F i).le (sub_nonneg.mpr (F.square p).2.2.2)
  linarith only [ha, hb, left_coordinates F]

/-- The left point is inside DEF. -/
theorem left_inside_DEF {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R) :
    InTriangle (P p) ptD (ptE l) (P (r k)) := by
  refine ⟨(left_is_triangle F).1, ?_, ?_⟩
  · rw [show sarea (ptE l) (P (r k)) (P p) = -sarea (ptE l) (P p) (P (r k)) from
      sarea_swap₂₃ (ptE l) (P p) (P (r k))]
    exact neg_pos.mpr (ep_right_negative F S k)
  · rw [sarea_swap₁₂ ptD (P (r k))]
    exact neg_pos.mpr (left_below_right_ray F k)

/-- The line through the left and free right points has the fixed signs at D, C, B and E. -/
theorem fixed_line_signs {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R) :
    0 < sarea ptD (P p) (P (r x)) ∧ 0 < sarea ptC (P p) (P (r x)) ∧
      sarea (ptB b) (P p) (P (r x)) < 0 ∧ sarea (ptE l) (P p) (P (r x)) < 0 := by
  let L := P p
  let X := P (r x)
  let w := 1 - b
  let u := 1 - L.2
  let v := 1 - X.2
  have hL := F.square p
  have hX := F.square (r x)
  have LX := left_coordinates F
  have hLR : L.1 < b := by
    linarith only [LX, mul_nonneg F.bottom_pos.le hL.2.2.1]
  have u0 : 0 ≤ u := sub_nonneg.mpr hL.2.2.2
  have v0 : 0 < v := sub_pos.mpr (right_below_top F x)
  have v1 : v ≤ 1 := by unfold v; linarith only [hX.2.2.1]
  have hXr := right_ray_pos F x
  rw [right_area] at hXr
  have D : 0 < sarea ptD L X := by
    have e : sarea ptD L X = u * X.1 - v * L.1 := by unfold ptD sarea u v; ring
    rw [e]
    have aa := mul_lt_mul_of_pos_right LX v0
    have bb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left v1 F.bottom_pos.le) u0
    have cc := mul_le_mul_of_nonneg_left (right_horizontal F x).le u0
    linarith only [aa, bb, cc]
  have C : 0 < sarea ptC L X := by
    have e : sarea ptC L X = (1 - L.1) * v - (1 - X.1) * u := by unfold ptC sarea u v; ring
    rw [e]
    have aa : w * u < 1 - L.1 := by
      unfold w u
      linarith only [hLR, mul_nonneg (show 0 ≤ 1 - b by linarith only [F.bottom_half]) hL.2.2.1]
    have bb : 1 - X.1 ≤ w * v := by unfold w v; linarith only [hXr]
    linarith only [mul_lt_mul_of_pos_right aa v0, mul_le_mul_of_nonneg_right bb u0]
  have B : sarea (ptB b) L X < 0 := by
    have e : sarea (ptB b) L X = (L.1 - b) * X.2 - L.2 * (X.1 - b) := by unfold ptB sarea; ring
    rw [e]
    have hY := (core_box F S).p_y.1
    have hY' : 0 < L.2 := by linarith only [hY]
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hLR.le) hX.2.2.1,
      mul_pos hY' (sub_pos.mpr (right_horizontal F x))]
  exact ⟨D, C, B, ep_right_negative F S x⟩

/-- The fixed signs imply the left point lies inside DEX. -/
theorem left_inside_DEX {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R) :
    InTriangle (P p) ptD (ptE l) (P (r x)) := by
  have h := fixed_line_signs F S
  refine ⟨(left_is_triangle F).1, ?_, ?_⟩
  · rw [sarea_swap₂₃ (ptE l) (P p) (P (r x))]
    exact neg_pos.mpr h.2.2.2
  · rw [sarea_cycle (P p) (P (r x)) ptD, sarea_cycle ptD (P p) (P (r x))]
    exact h.1

/-- Convexity excludes a positive H sign followed by a negative F sign. -/
theorem no_positive_negative {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R)
    (hh : 0 < sarea (P (r j)) (P p) (P (r x))) (hk : sarea (P (r k)) (P p) (P (r x)) < 0) :
    False := by
  let B := ptB b
  let H := P (r j)
  let K := P (r k)
  let C := ptC
  let L := P p
  let X := P (r x)
  have hull := anchors_convex F S
  have hBHK : 0 < sarea B H K := hull 2 3 4 (by decide) (by decide)
  have hBHC : 0 < sarea B H C := hull 2 3 5 (by decide) (by decide)
  have hHKC : 0 < sarea H K C := hull 3 4 5 (by decide) (by decide)
  have hKBC : sarea K B C < 0 := by rw [sarea_swap₁₂ B K C]; exact neg_neg_of_pos (hull 2 4 5 (by decide) (by decide))
  have outer := fixed_line_signs F S
  have e := line_identity L X B H K C
  rw [sarea_cycle C L X, sarea_cycle K L X, sarea_cycle B L X, sarea_cycle H L X] at e
  linarith only [e, mul_pos hBHK outer.2.1, mul_neg_of_pos_of_neg hBHC hk,
    mul_neg_of_pos_of_neg hHKC outer.2.2.1, mul_neg_of_neg_of_pos hKBC hh]

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
