module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.AnchorGeometry
public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.Placement

/-!
# Two occupied triangles in the opposite-side EC cut
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular

open Nine.CornerFamilies Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)
local notation "τ" => ((93073 : ℝ) / 1000000)
local notation "K" => (4 + 2 * Real.sqrt (3 : ℝ))

variable {F : Frame}

theorem fine_floor (F : Frame) : τ / 2 ≤ minTriangleArea F.vertices := by
  norm_num
  exact F.floor

theorem fine_signed (F : Frame) (i j k : Fin 10) (h : 0 < sarea (F.vertices i) (F.vertices j) (F.vertices k)) :
    τ ≤ sarea (F.vertices i) (F.vertices j) (F.vertices k) := by
  have hij : i ≠ j := by rintro rfl; rw [sarea_self₁₂] at h; exact h.false
  have hjk : j ≠ k := by rintro rfl; rw [sarea_self₂₃] at h; exact h.false
  have hik : i ≠ k := by rintro rfl; rw [sarea_self₁₃] at h; exact h.false
  have hh := sarea_ge_of_le_min_of_pos (by norm_num : 0 < τ / 2) (fine_floor F) i j k h hij hjk hik
  linarith only [hh]

theorem fine_fan_floor (F : Frame) (i j k u : Fin 10)
    (h : InTriangle (F.vertices u) (F.vertices i) (F.vertices j) (F.vertices k)) :
    3 * τ ≤ sarea (F.vertices i) (F.vertices j) (F.vertices k) := by
  linarith only [fine_signed F i j u h.1, fine_signed F j k u h.2.1, fine_signed F k i u h.2.2,
    sarea_add_sarea_add_sarea (F.vertices i) (F.vertices j) (F.vertices k) (F.vertices u)]

theorem fine_two_floor (F : Frame) (i j k p q : Fin 10)
    (hi : Function.Injective (![i, j, k, p, q] : Fin 5 → Fin 10))
    (hp : InTriangle (F.vertices p) (F.vertices i) (F.vertices j) (F.vertices k))
    (hq : InTriangle (F.vertices q) (F.vertices i) (F.vertices j) (F.vertices k)) :
    K * τ ≤ sarea (F.vertices i) (F.vertices j) (F.vertices k) := by
  have h := min_sub (fine_floor F)
    ![F.vertices i, F.vertices j, F.vertices k, F.vertices p, F.vertices q] ![i, j, k, p, q]
    (by decide) hi (fun i => by fin_cases i <;> rfl)
  have a := two_ccw (by norm_num : 0 < τ / 2) hp hq h
  nlinarith only [a]

theorem p_y_z (M : Placement F) : 0 < sarea F.P (Y F) (Z F) := by
  rw [← sarea_cycle F.P (Y F) (Z F)]
  apply positive_at_interior M.lower
  · rw [sarea_cycle F.D (Y F) (Z F)]
    exact M.middle.1
  · rw [sarea_cycle F.B (Y F) (Z F)]
    exact (occupancies M.mesh).z_cb_y.2.1.le
  · rw [sarea_self₁₃]

theorem central_y_c (_M : Mesh F) {U : Point} (hU : InTriangle U F.D F.B F.C) :
    0 < sarea (Y F) F.C U := by
  apply positive_at_interior hU
  · rw [sarea_cycle F.D (Y F) F.C]
    exact d_y_c_pos F
  · rw [← sarea_cycle (Y F) F.C F.B]
    exact (F.right_ccw 2).le
  · rw [sarea_self₂₃]

theorem e_y_z (M : Placement F) : 0 < sarea F.E (Y F) (Z F) := by
  have d := M.middle.1
  have b := (occupancies M.mesh).z_cb_y.2.1
  have hz := height_floor F (coordinates M.mesh).z_y_floor (show 0 ≤ (Z F).2 from (F.right_mem 3).2.2.1)
  have hy := (coordinates M.mesh).y_height
  have le_yz : (Y F).2 ≤ (Z F).2 := by linarith only [hz, hy]
  by_cases x : (Z F).1 ≤ (Y F).1
  · have e : sarea F.E (Y F) (Z F) =
        sarea F.D (Y F) (Z F) + (1 - F.l) * ((Y F).1 - (Z F).1) := by
      unfold Frame.D Frame.E ptD ptE sarea; ring
    rw [e]
    exact add_pos_of_pos_of_nonneg d (mul_nonneg (sub_nonneg.mpr F.left_lt.le) (sub_nonneg.mpr x))
  · have e : sarea F.E (Y F) (Z F) = sarea F.B (Y F) (Z F) +
        F.b * ((Z F).2 - (Y F).2) + F.l * ((Z F).1 - (Y F).1) := by
      unfold Frame.E Frame.B ptE ptB sarea; ring
    rw [e]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg b (mul_nonneg F.bottom_pos.le (sub_nonneg.mpr le_yz)))
      (mul_nonneg F.left_pos.le (sub_nonneg.mpr (le_of_not_ge x)))

theorem z_in_e_y_c (M : Placement F) : InTriangle (Z F) F.E (Y F) F.C :=
  ⟨e_y_z M, (occupancies M.mesh).z_cb_y.2.2, by
    rw [sarea_swap₁₂]; exact neg_pos.mpr (right_below_e_c F 3)⟩

theorem q_height (M : Placement F) : (49 / 100 : ℝ) < F.Q.2 := by
  have e : sarea F.D (X F) F.Q + sarea (X F) F.C F.Q = F.Q.2 - (X F).2 := by
    unfold Frame.C Frame.D ptC ptD sarea; ring
  have a := F.signed 0 7 5 M.upper.1
  have b := F.signed 7 1 5 M.upper.2.1
  change σ ≤ sarea F.D (X F) F.Q at a
  change σ ≤ sarea (X F) F.C F.Q at b
  have x := height_floor F (coordinates M.mesh).x_y_floor (show 0 ≤ (X F).2 from (F.right_mem 1).2.2.1)
  linarith only [a, b, e, x]

theorem e_y_q (M : Placement F) : 0 < sarea F.E (Y F) F.Q := by
  have d := coordinates M.mesh
  have X : (5 * σ : ℝ) ≤ (Y F).1 := by linarith only [d.y_bound, d.y_y_floor, F.bottom_floor]
  have YY : (Y F).1 ≤ 1 := (F.right_mem 2).2.1
  have e : sarea F.E (Y F) F.Q =
      (Y F).1 * (F.Q.2 - F.l) - ((Y F).2 - F.l) * F.Q.1 := by
    unfold Frame.E ptE sarea
    ring
  rw [e]
  by_cases c : (Y F).2 ≤ F.l
  · exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr c) F.q_mem.1)
      (mul_pos (by linarith only [X]) (by linarith only [q_height M, l_cap M.mesh])))
  · have a := mul_le_mul_of_nonneg_left F.q_mem.2.1 (sub_nonneg.mpr (le_of_not_ge c))
    have b := mul_le_mul (show (49 / 100 : ℝ) ≤ F.Q.2 from (q_height M).le) X (by norm_num : 0 ≤ 5 * σ)
      F.q_mem.2.2.1
    have cc := mul_nonneg F.left_pos.le (sub_nonneg.mpr YY)
    linarith only [a, b, cc, d.y_height]

theorem q_in_e_y_c (M : Placement F) (below : sarea F.E F.C F.Q < 0) :
    InTriangle F.Q F.E (Y F) F.C :=
  ⟨e_y_q M, central_y_c M.mesh F.q_central, by rw [sarea_swap₁₂]; exact neg_pos.mpr below⟩

theorem central_at_Y (M : Placement F) : sarea F.P F.Q (Y F) < 0 := by
  have qyd : 0 < sarea F.D (Y F) F.Q := by
    exact positive_at_interior (inTri_rot M.upper) (d_y_x_pos M.mesh) (d_y_c_pos F).le
      (by rw [sarea_self₁₃])
  have qby : 0 < sarea F.B (Y F) F.Q := by
    apply positive_at_interior (show InTriangle F.Q F.D F.B F.C from F.q_central)
    · rw [sarea_cycle F.D F.B (Y F)]; exact d_b_right F 2
    · rw [sarea_self₁₃]
    · rw [sarea_cycle F.C F.B (Y F)]; exact (F.right_ccw 2).le
  have pdy : sarea F.D (Y F) F.P < 0 := by
    rw [sarea_swap₁₂ (Y F) F.D F.P]
    exact neg_neg_of_pos M.lower.2.2
  have e : sarea F.D F.B (Y F) * sarea F.P F.Q (Y F) =
      sarea F.D (Y F) F.P * sarea F.B (Y F) F.Q - sarea F.D (Y F) F.Q * sarea F.B (Y F) F.P := by
    unfold sarea
    ring
  have a := mul_neg_of_neg_of_pos pdy qby
  have b := mul_pos qyd M.lower.2.1
  have c : sarea F.D F.B (Y F) * sarea F.P F.Q (Y F) < 0 := by linarith only [a, b, e]
  exact neg_of_mul_neg_right c (d_b_right F 2).le

theorem c_p_z (F : Frame) : 0 < sarea F.C F.P (Z F) := by
  rw [← sarea_cycle F.C F.P (Z F), ← sarea_cycle F.P (Z F) F.C]
  apply positive_at_interior (show InTriangle F.P F.D F.B F.C from F.p_central)
  · rw [← sarea_cycle (Z F) F.C F.D, top_formula]
    exact sub_pos.mpr (below_top F 9 (F.right_mem 3).2.2.2)
  · rw [← sarea_cycle (Z F) F.C F.B]
    exact (F.right_ccw 3).le
  · rw [sarea_self₂₃]

theorem z_in_p_y_c (M : Placement F) : InTriangle (Z F) F.P (Y F) F.C :=
  ⟨p_y_z M, (occupancies M.mesh).z_cb_y.2.2, c_p_z F⟩

theorem c_p_q_cut (above : 0 < sarea F.E F.C F.P) (below : sarea F.E F.C F.Q < 0) :
    0 < sarea F.C F.P F.Q := by
  have h := F.signed 2 1 4 above
  have j := F.signed 1 2 5 (by change 0 < sarea F.C F.E F.Q; rw [sarea_swap₁₂]; exact neg_pos.mpr below)
  change σ ≤ sarea F.E F.C F.P at h
  change σ ≤ sarea F.C F.E F.Q at j
  rw [sarea_swap₁₂ F.E F.C, e_c_formula] at j
  rw [e_c_formula] at h
  have p : F.P.1 < 1 := by
    have s := F.p_central.2.1
    change 0 < sarea F.B F.C F.P at s
    rw [sarea_swap₁₂ F.C F.B, F.right_area] at s
    have a := mul_nonneg (sub_nonneg.mpr F.bottom_lt.le) (sub_nonneg.mpr F.p_mem.2.2.2)
    linarith only [s, a]
  have a := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr F.q_mem.2.1)
  have b := mul_le_mul_of_nonneg_right j (sub_nonneg.mpr p.le)
  have e : sarea F.C F.P F.Q = (1 - F.P.1) * (1 - F.Q.2) - (1 - F.P.2) * (1 - F.Q.1) := by
    unfold Frame.C ptC sarea; ring
  rw [e]
  linarith only [a, b, mul_pos (by norm_num : 0 < σ) (sub_pos.mpr p),
    mul_nonneg (by norm_num : 0 ≤ σ) (sub_nonneg.mpr F.q_mem.2.1)]

theorem q_in_p_y_c (M : Placement F) (above : 0 < sarea F.E F.C F.P) (below : sarea F.E F.C F.Q < 0) :
    InTriangle F.Q F.P (Y F) F.C :=
  ⟨by rw [sarea_swap₂₃ F.P F.Q]; exact neg_pos.mpr (central_at_Y M),
    central_y_c M.mesh F.q_central, c_p_q_cut above below⟩

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular
