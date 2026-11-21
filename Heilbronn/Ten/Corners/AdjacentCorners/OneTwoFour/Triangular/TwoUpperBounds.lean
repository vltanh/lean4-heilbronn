module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.TwoUpperGeometry

/-!
# The twelve coordinate intervals for the two-upper certificate
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular

local notation "σ" => ((93 : ℝ) / 1000)
local notation "κ" => ((149 : ℝ) / 20)
local notation "γ" => ((177 : ℝ) / 20)
local notation "b₀" => (σ / (89 / 100))

variable {F : Frame}

theorem left_contact_floor_two_upper (M : Mesh F) : (11 / 100 : ℝ) < F.l := by
  have h := F.signed 2 3 8 (e_b_right F 2)
  change σ ≤ sarea F.E F.B (Y F) at h
  rw [e_b_formula] at h
  have d := coordinates M
  have y : 0 ≤ (Y F).1 - F.b := sub_nonneg.mpr (F.right_x 2).le
  have first : (1 / 10 : ℝ) < F.l := by
    by_contra! e
    have a := mul_le_mul_of_nonneg_right e y
    have b := mul_le_mul_of_nonneg_left d.y_height.le F.bottom_pos.le
    linarith only [h, a, b, d.y_x_cap, b_cap M]
  have b_first : (31 / 300 : ℝ) < F.b := by
    have a := mul_lt_mul_of_pos_right (show 1 - F.l < (9 / 10 : ℝ) by linarith only [first]) F.bottom_pos
    linarith only [a, F.bq_floor]
  have y_cap : (Y F).2 < 93 / 500 := by
    have a := mul_le_mul_of_nonneg_right (show 1 - F.b ≤ (1 - 31 / 300 : ℝ) by linarith only [b_first])
      (sub_nonneg.mpr (show (Y F).2 ≤ 1 from (F.right_mem 2).2.2.2))
    linarith only [a, right_complement M]
  by_contra! e
  have a := mul_le_mul_of_nonneg_right e y
  have b := mul_le_mul_of_nonneg_left y_cap.le F.bottom_pos.le
  linarith only [h, a, b, d.y_x_cap, b_cap M]

theorem bottom_floor_two_upper (M : Mesh F) : b₀ ≤ F.b := by
  have h := mul_le_mul_of_nonneg_left (show 1 - F.l ≤ (89 / 100 : ℝ) by
    linarith only [left_contact_floor_two_upper M]) F.bottom_pos.le
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 89 / 100)]
  linarith only [h, F.bq_floor]

theorem right_height_bound_two_upper (M : Mesh F) : (R F).2 ≤ 81 / 1000 ∧ (Y F).2 ≤ 185 / 1000 := by
  have wu : 1 - F.b ≤ 1 - b₀ := by linarith only [bottom_floor_two_upper M]
  have r_hi : (R F).1 ≤ 1 := (F.right_mem 0).2.1
  have rc := (area_bounds M).outer
  rw [outer_formula] at rc
  have a := mul_le_mul_of_nonneg_right gamma_lower.le (by norm_num : 0 ≤ σ)
  have cap_r := mul_le_mul_of_nonneg_right wu (sub_nonneg.mpr (show (R F).2 ≤ 1 from (F.right_mem 0).2.2.2))
  have cap_y := mul_le_mul_of_nonneg_right wu (sub_nonneg.mpr (show (Y F).2 ≤ 1 from (F.right_mem 2).2.2.2))
  exact ⟨by linarith only [rc, r_hi, a, cap_r], by linarith only [right_complement M, cap_y]⟩

theorem x_z_height_two_upper (M : Mesh F) :
    (311 / 1000 ≤ (Z F).2 ∧ (Z F).2 ≤ 585 / 1000) ∧
    (311 / 1000 ≤ (X F).2 ∧ (X F).2 ≤ 585 / 1000) := by
  have wu : 1 - F.b ≤ 1 - b₀ := by linarith only [bottom_floor_two_upper M]
  have g := coordinates M
  have zx := mul_le_mul_of_nonneg_right wu (show 0 ≤ (Z F).2 from (F.right_mem 3).2.2.1)
  have xx := mul_le_mul_of_nonneg_right wu (show 0 ≤ (X F).2 from (F.right_mem 1).2.2.1)
  have zc := mul_le_mul_of_nonneg_right wu (sub_nonneg.mpr (show (Z F).2 ≤ 1 from (F.right_mem 3).2.2.2))
  have xc := mul_le_mul_of_nonneg_right wu (sub_nonneg.mpr (show (X F).2 ≤ 1 from (F.right_mem 1).2.2.2))
  have zl : 4 * σ ≤ (1 - F.b) * (1 - (Z F).2) := by linarith only [g.z_bound, g.z_x_cap]
  have xl : 4 * σ ≤ (1 - F.b) * (1 - (X F).2) := by linarith only [g.x_bound, g.x_cap]
  exact ⟨⟨by linarith only [zx, g.z_y_floor], by linarith only [zc, zl]⟩,
    ⟨by linarith only [xx, g.x_y_floor], by linarith only [xc, xl]⟩⟩

theorem y_bounds_two_upper (M : Placement F) (up : κ * σ ≤ 1 - F.l) :
    σ / (185 / 1000) ≤ (Y F).1 ∧ σ / (1 - 3 * σ) ≤ (Y F).2 := by
  have h := y_product M up
  have a := mul_le_mul_of_nonneg_left (right_height_bound_two_upper M.mesh).2
    (show 0 ≤ (Y F).1 from (F.right_mem 2).1)
  have b := mul_le_mul_of_nonneg_right (coordinates M.mesh).y_x_cap
    (show 0 ≤ (Y F).2 from (F.right_mem 2).2.2.1)
  exact ⟨by linarith only [h, a], by linarith only [h, b]⟩

theorem p_x_box_low (M : Placement F) (up : κ * σ ≤ 1 - F.l) :
    σ + 3 * σ * b₀ ≤ F.P.1 := by
  have v := mul_le_mul (bottom_floor_two_upper M.mesh)
    (show 3 * σ ≤ 1 - F.P.2 by linarith only [p_y_strong_cap M up])
    (by norm_num : 0 ≤ 3 * σ) F.bottom_pos.le
  linarith only [dbp_floor F, v]

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular
