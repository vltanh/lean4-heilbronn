module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.LowerPGeometry
public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.OneUpperGeometry

/-!
# The vacant EBR fan and the second distributed triangle
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular

open Nine.CornerFamilies Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)
local notation "κ" => ((149 : ℝ) / 20)
local notation "γ" => ((177 : ℝ) / 20)
local notation "τ" => ((93073 : ℝ) / 1000000)

variable {F : Frame}

theorem d_e_formula (F : Frame) (U : Point) : sarea F.D F.E U = (1 - F.l) * U.1 := by
  unfold Frame.D Frame.E ptD ptE sarea
  ring

theorem d_e_central {U : Point} (h : InTriangle U F.D F.B F.C) (hU : U ∈ unitSquare) :
    0 < sarea F.D F.E U := by
  have t := h.1
  rw [d_b_formula] at t
  rw [d_e_formula]
  have a := mul_nonneg F.bottom_pos.le (sub_nonneg.mpr hU.2.2.2)
  exact mul_pos (sub_pos.mpr F.left_lt) (by linarith only [t, a])

theorem both_upper_gap (p : 0 < sarea F.E F.C F.P) (q : 0 < sarea F.E F.C F.Q) :
    κ * σ ≤ 1 - F.l := by
  have a : InTriangle F.P F.D F.E F.C :=
    ⟨d_e_central F.p_central F.p_mem, p, F.p_central.2.2⟩
  have b : InTriangle F.Q F.D F.E F.C :=
    ⟨d_e_central F.q_central F.q_mem, q, F.q_central.2.2⟩
  have h := fine_two_floor F 0 2 1 4 5 (by decide) a b
  change (4 + 2 * Real.sqrt 3) * τ ≤ sarea F.D F.E F.C at h
  rw [d_e_formula] at h
  have ht := mul_le_mul k_lower.le (show σ ≤ τ by norm_num) (by norm_num : 0 ≤ σ)
    (show 0 ≤ 4 + 2 * Real.sqrt 3 by positivity)
  change (4 + 2 * Real.sqrt 3) * τ ≤ (1 - F.l) * 1 at h
  linarith only [h, ht]

private def small_bottom_bound (b : ℝ) : ℝ := 1 - σ * ((1 - b) / b + γ * b / (1 - b))

private def large_bottom_bound (b : ℝ) : ℝ := 1 - σ * (κ * (1 - b) + γ * b / (1 - b))

private theorem small_bottom_mono {b : ℝ} (hb : 0 < b) (hb' : b ≤ 20 / 149) :
    small_bottom_bound b ≤ small_bottom_bound (20 / 149) := by
  let c : ℝ := 20 / 149
  have c0 : 0 < c := by norm_num [c]
  have cw : 0 < 1 - c := by norm_num [c]
  have bw : 0 < 1 - b := by linarith only [hb']
  have q : 0 ≤ 1 / (b * c) - γ / ((1 - b) * (1 - c)) := by
    rw [sub_nonneg, div_le_div_iff₀ (mul_pos bw cw) (mul_pos hb c0)]
    unfold c
    linarith only [hb']
  have e : small_bottom_bound c - small_bottom_bound b =
      σ * (c - b) * (1 / (b * c) - γ / ((1 - b) * (1 - c))) := by
    unfold small_bottom_bound
    field_simp [hb.ne', c0.ne', bw.ne', cw.ne']
    ring
  exact sub_nonneg.mp (e.symm ▸ mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hb')) q)

private theorem large_bottom_mono {b : ℝ} (hb : (20 / 149 : ℝ) ≤ b) (hb' : b < 1) :
    large_bottom_bound b ≤ large_bottom_bound (20 / 149) := by
  let c : ℝ := 20 / 149
  have cw : 0 < 1 - c := by norm_num [c]
  have bw : 0 < 1 - b := sub_pos.mpr hb'
  have q : 0 ≤ γ / ((1 - b) * (1 - c)) - κ := by
    rw [sub_nonneg, le_div_iff₀ (mul_pos bw cw)]
    unfold c
    linarith only [hb]
  have e : large_bottom_bound c - large_bottom_bound b =
      σ * (b - c) * (γ / ((1 - b) * (1 - c)) - κ) := by
    unfold large_bottom_bound
    field_simp [bw.ne', cw.ne']
    ring
  exact sub_nonneg.mp (e.symm ▸ mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hb)) q)

theorem e_b_r_small (M : Mesh F) (up : κ * σ ≤ 1 - F.l) : sarea F.E F.B (R F) < 3 * σ := by
  have r1 : (R F).1 ≤ 1 := (F.right_mem 0).2.1
  have a := mul_le_mul_of_nonneg_left (show (R F).1 - F.b ≤ 1 - F.b by linarith only [r1]) F.left_pos.le
  have v : (R F).2 ≤ 1 - γ * σ / (1 - F.b) := by
    rw [le_sub_comm, div_le_iff₀ (sub_pos.mpr F.bottom_lt)]
    have s := mul_le_mul_of_nonneg_right gamma_lower.le (by norm_num : 0 ≤ σ)
    have t := (area_bounds M).outer
    rw [outer_formula] at t
    linarith only [t, s, r1]
  have b := mul_le_mul_of_nonneg_left v F.bottom_pos.le
  rw [e_b_formula]
  have e : F.b * (1 - γ * σ / (1 - F.b)) + F.l * (1 - F.b) =
      1 - (1 - F.b) * (1 - F.l) - γ * σ * F.b / (1 - F.b) := by ring
  rcases le_total F.b (20 / 149) with hc | hc
  · have h : σ / F.b ≤ 1 - F.l := by
      rw [div_le_iff₀ F.bottom_pos]
      simpa only [mul_comm] using F.bq_floor
    have hh := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr F.bottom_lt.le)
    have cap : F.l * ((R F).1 - F.b) + F.b * (R F).2 ≤ small_bottom_bound F.b := by
      have sb : small_bottom_bound F.b =
          1 - σ * ((1 - F.b) / F.b) - γ * σ * F.b / (1 - F.b) := by
        unfold small_bottom_bound
        ring
      rw [sb]
      have eq : (1 - F.b) * (σ / F.b) = σ * ((1 - F.b) / F.b) := by ring
      rw [eq] at hh
      linarith only [a, b, e, hh]
    exact (cap.trans (small_bottom_mono F.bottom_pos hc)).trans_lt (by norm_num [small_bottom_bound])
  · have hh := mul_le_mul_of_nonneg_left up (sub_nonneg.mpr F.bottom_lt.le)
    have cap : F.l * ((R F).1 - F.b) + F.b * (R F).2 ≤ large_bottom_bound F.b := by
      have sb : large_bottom_bound F.b = 1 - (1 - F.b) * (κ * σ) - γ * σ * F.b / (1 - F.b) := by
        unfold large_bottom_bound
        ring
      rw [sb]
      linarith only [a, b, e, hh]
    exact (cap.trans (large_bottom_mono hc F.bottom_lt)).trans_lt (by norm_num [large_bottom_bound])

theorem y_above_er (M : Placement F) (up : κ * σ ≤ 1 - F.l) :
    0 < sarea F.E (R F) (Y F) := by
  have nz := F.nonzero 2 6 8 (by decide) (by decide) (by decide)
  change sarea F.E (R F) (Y F) ≠ 0 at nz
  rcases nz.lt_or_gt with h | h
  · have y : InTriangle (Y F) F.E F.B (R F) := ⟨e_b_right F 2, (occupancies M.mesh).y_br_z.1, by
      rw [sarea_swap₁₂]; exact neg_pos.mpr h⟩
    exact ((e_b_r_small M.mesh up).not_ge (fan_floor F 2 3 6 8 y)).elim
  · exact h

theorem y_in_e_r_c (M : Placement F) (up : κ * σ ≤ 1 - F.l) :
    InTriangle (Y F) F.E (R F) F.C :=
  ⟨y_above_er M up, lt_of_lt_of_le (by norm_num : 0 < 3 * σ) (area_bounds M.mesh).rc_y,
    by rw [sarea_swap₁₂]; exact neg_pos.mpr (right_below_e_c F 2)⟩

theorem y_product (M : Placement F) (up : κ * σ ≤ 1 - F.l) : σ ≤ (Y F).1 * (Y F).2 := by
  have ry := F.signed 2 6 8 (y_above_er M up)
  have byy := F.signed 2 3 8 (e_b_right F 2)
  change σ ≤ sarea F.E (R F) (Y F) at ry
  change σ ≤ sarea F.E F.B (Y F) at byy
  rw [e_r_formula] at ry
  rw [e_b_formula] at byy
  have g := coordinates M.mesh
  have d : 0 ≤ (R F).1 - (Y F).1 := by linarith only [g.r_floor, F.bottom_floor, g.y_x_cap]
  have b : 0 ≤ (Y F).1 - F.b := sub_nonneg.mpr (F.right_x 2).le
  have rpos : 0 < (R F).1 - F.b := sub_pos.mpr (F.right_x 0)
  have a := mul_le_mul_of_nonneg_right ry b
  have c := mul_le_mul_of_nonneg_right byy d
  have e := mul_nonneg (mul_nonneg (show 0 ≤ (R F).2 from (F.right_mem 0).2.2.1) b)
    (show 0 ≤ (Y F).1 from (F.right_mem 2).1)
  have fin : σ * ((R F).1 - F.b) ≤ (Y F).1 * (Y F).2 * ((R F).1 - F.b) := by
    linarith only [a, c, e]
  exact le_of_mul_le_mul_right fin rpos

theorem e_z_x_neg (M : Placement F) (up : κ * σ ≤ 1 - F.l) : sarea F.E (Z F) (X F) < 0 := by
  have x := x_in_e_r_c M.mesh
  have y := y_in_e_r_c M up
  have z := z_in_e_r_c M.mesh
  have floor := min_sub F.ordinary_floor ![F.E, R F, F.C, X F, Y F, Z F] ![2, 6, 1, 7, 8, 9]
    (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have dist : Distributed F.E (R F) F.C (X F) (Y F) (Z F) := by
    by_contra h
    have cap := triangleArea_le_half_of_mem_unitSquare F.E (R F) F.C
      ⟨by rfl, by norm_num [Frame.E, ptE], F.left_pos.le, F.left_lt.le⟩ (F.right_mem 0)
      (by norm_num [Frame.C, ptC, unitSquare])
    have lb := ClusteredTriangle.minTriangleArea_lt_of_clustered (Or.inl x) (Or.inl y) (Or.inl z) h
    linarith only [cap, lb, floor]
  obtain ⟨-, -, -, -, -, -, -, byx, -, -, -, -, -⟩ := mesh_ccw (outer_pos F) M.mesh
  have hh := coordinates M.mesh
  have hx := height_floor F hh.x_y_floor (show 0 ≤ (X F).2 from (F.right_mem 1).2.2.1)
  have d : 0 ≤ (X F).2 - (Y F).2 := by linarith only [hx, hh.y_height]
  have exy : 0 < sarea (X F) F.E (Y F) := by
    have j : sarea (X F) F.E (Y F) = sarea F.B (Y F) (X F) +
        F.l * ((X F).1 - (Y F).1) + F.b * ((X F).2 - (Y F).2) := by
      unfold Frame.E Frame.B ptE ptB sarea
      ring
    rw [j]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg byx (mul_nonneg F.left_pos.le (sub_nonneg.mpr (x_separates M.mesh).1.le)))
      (mul_nonneg F.bottom_pos.le d)
  have yfan : InTriangle (Y F) F.E (R F) (X F) := ⟨y.1, (occupancies M.mesh).y_br_x.2.1, exy⟩
  rcases fan_cases x z (F.nonzero 7 2 9 (by decide) (by decide) (by decide))
    (F.nonzero 7 6 9 (by decide) (by decide) (by decide))
    (F.nonzero 7 1 9 (by decide) (by decide) (by decide)) with h | h | h
  · exact (dist.2.2.2.1.1 ⟨Or.inl yfan, Or.inl h⟩).elim
  · have a : 0 < sarea (R F) (X F) (Z F) := by
      rw [sarea_cycle (Z F) (R F) (X F)]
      exact (occupancies M.mesh).x_rc_z.2.2
    have b := h.2.2
    rw [sarea_swap₁₂] at b
    linarith only [a, b]
  · rw [sarea_swap₂₃ F.E (X F) (Z F)]
    exact neg_neg_of_pos h.2.1

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular
