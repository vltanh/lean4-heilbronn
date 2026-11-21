module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.OneUpperGeometry

/-!
# Consequences when the lower central point is above EC
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular

open Nine.CornerFamilies Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)
local notation "κ" => ((149 : ℝ) / 20)
local notation "K" => (4 + 2 * Real.sqrt (3 : ℝ))

variable {F : Frame}

theorem dbp_floor (F : Frame) : σ ≤ F.P.1 - F.b * (1 - F.P.2) := by
  have h := F.signed 0 3 4 F.p_central.1
  change σ ≤ sarea F.D F.B F.P at h
  rwa [d_b_formula] at h

theorem p_x_floor (F : Frame) : σ ≤ F.P.1 := by
  linarith only [dbp_floor F, mul_nonneg F.bottom_pos.le (sub_nonneg.mpr F.p_mem.2.2.2)]

theorem p_y_minus_x (above : 0 < sarea F.E F.C F.P) : σ ≤ F.P.2 - F.P.1 := by
  have h := F.signed 2 1 4 above
  change σ ≤ sarea F.E F.C F.P at h
  rw [e_c_formula] at h
  linarith only [h, mul_nonneg F.left_pos.le (sub_nonneg.mpr F.p_mem.2.1)]

theorem d_p_y (M : Placement F) : 0 < sarea F.D F.P (Y F) := by
  rw [sarea_cycle (Y F) F.D F.P]
  exact M.lower.2.2

theorem p_x_coarse (M : Placement F) (above : 0 < sarea F.E F.C F.P) : F.P.1 < 37 / 100 := by
  have g := coordinates M.mesh
  have e := F.signed 0 4 8 (d_p_y M)
  change σ ≤ sarea F.D F.P (Y F) at e
  have eq : sarea F.D F.P (Y F) = (Y F).1 * (1 - F.P.2) - F.P.1 * (1 - (Y F).2) := by
    unfold Frame.D ptD sarea
    ring
  rw [eq] at e
  have h := mul_le_mul_of_nonneg_right g.y_x_cap (sub_nonneg.mpr F.p_mem.2.2.2)
  have j := mul_le_mul_of_nonneg_left (show (4 / 5 : ℝ) ≤ 1 - (Y F).2 by linarith only [g.y_height]) F.p_mem.1
  linarith only [e, h, j, p_y_minus_x above]

theorem p_y_coarse (M : Placement F) : F.P.2 < 3 / 4 := by
  let L := sarea F.D F.B (Y F)
  have e : L * (1 - F.P.2) = sarea (Y F) F.D F.P +
      (1 - (Y F).2) * sarea F.D F.B F.P := by
    unfold L Frame.D Frame.B ptD ptB sarea
    ring
  have d := F.signed 0 3 4 M.lower.1
  have p := F.signed 8 0 4 M.lower.2.2
  change σ ≤ sarea F.D F.B F.P at d
  change σ ≤ sarea (Y F) F.D F.P at p
  have t := mul_le_mul_of_nonneg_left d (sub_nonneg.mpr (show (Y F).2 ≤ 1 from (F.right_mem 2).2.2.2))
  have hy := (coordinates M.mesh).y_height
  by_contra! h
  have le := mul_le_mul_of_nonneg_left (show 1 - F.P.2 ≤ (1 / 4 : ℝ) by linarith only [h])
    (show 0 ≤ L from (d_b_right F 2).le)
  have cap : L ≤ 602053 / 907000 := fan_lower_cap M.mesh
  linarith only [e, d, p, t, hy, le, cap]

theorem p_y_strong_floor (M : Placement F) (above : 0 < sarea F.E F.C F.P) : (9 / 20 : ℝ) < F.P.2 := by
  have a := F.signed 2 3 4 (e_b_central F.p_central F.p_mem)
  have b := F.signed 2 1 4 above
  change σ ≤ sarea F.E F.B F.P at a
  change σ ≤ sarea F.E F.C F.P at b
  rw [e_b_formula] at a
  rw [e_c_formula] at b
  have delta : 0 ≤ F.P.2 - F.l := by
    linarith only [b, mul_nonneg (sub_nonneg.mpr F.left_lt.le) F.p_mem.1]
  have B := mul_le_mul_of_nonneg_right (show F.b ≤ (9 / 50 : ℝ) by linarith only [b_cap M.mesh]) delta
  have C := mul_le_mul_of_nonneg_left b F.left_pos.le
  have d := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr F.left_lt.le)
  have E := mul_le_mul_of_nonneg_right B (sub_nonneg.mpr F.left_lt.le)
  by_contra! h
  have A := mul_le_mul_of_nonneg_right h (show 0 ≤ (9 / 50 : ℝ) * (1 - F.l) + F.l by
    exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr F.left_lt.le)) F.left_pos.le)
  linarith only [C, d, E, A, sq_nonneg (F.l - 189 / 1640)]

theorem pr_y_neg (M : Placement F) (above : 0 < sarea F.E F.C F.P) : sarea F.P (R F) (Y F) < 0 := by
  have g := coordinates M.mesh
  have ylo : (5 * σ : ℝ) ≤ (Y F).1 := by linarith only [g.y_bound, g.y_y_floor, F.bottom_floor]
  have py : F.P.1 ≤ (Y F).1 := by linarith only [p_x_coarse M above, ylo]
  have ry : (Y F).1 ≤ (R F).1 := by linarith only [g.r_floor, F.bottom_floor, g.y_x_cap]
  have u := mul_le_mul_of_nonneg_right g.y_height.le (sub_nonneg.mpr (py.trans ry))
  have v := mul_le_mul_of_nonneg_right (p_y_strong_floor M above).le (sub_nonneg.mpr ry)
  have w := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (R F).2 from (F.right_mem 0).2.2.1)
    (sub_nonpos.mpr py)
  have eq : sarea F.P (R F) (Y F) = ((R F).1 - F.P.1) * (Y F).2 -
      ((R F).1 - (Y F).1) * F.P.2 + (R F).2 * (F.P.1 - (Y F).1) := by unfold sarea; ring
  have cap : sarea F.P (R F) (Y F) < σ := by
    rw [eq]
    linarith only [u, v, w, p_x_floor F, g.y_x_cap, g.r_floor, F.bottom_floor]
  have nz := F.nonzero 4 6 8 (by decide) (by decide) (by decide)
  change sarea F.P (R F) (Y F) ≠ 0 at nz
  rcases nz.lt_or_gt with h | h
  · exact h
  · exact (cap.not_ge (F.signed 4 6 8 h)).elim

theorem b_right_central (F : Frame) (i : Fin 4) {U : Point} (h : InTriangle U F.D F.B F.C) :
    0 < sarea F.B (F.right i) U := by
  apply positive_at_interior h
  · rw [sarea_cycle F.D F.B (F.right i)]
    exact d_b_right F i
  · rw [sarea_self₁₃]
  · rw [sarea_cycle F.C F.B (F.right i)]
    exact (F.right_ccw i).le

theorem p_r_z (M : Placement F) (above : 0 < sarea F.E F.C F.P) : 0 < sarea F.P (R F) (Z F) := by
  have py : InTriangle (Y F) F.B (R F) F.P :=
    ⟨(occupancies M.mesh).y_br_z.1, by rw [sarea_swap₁₂]; exact neg_pos.mpr (pr_y_neg M above),
      by rw [← sarea_cycle F.P F.B (Y F)]; exact b_right_central F 2 F.p_central⟩
  have cap : sarea F.B (R F) F.P < K * σ := by
    rw [bottom_weighted]
    have h := (coordinates M.mesh).r_height
    have r : (R F).1 ≤ 1 := (F.right_mem 0).2.1
    have ra : 0 ≤ (R F).1 - F.b := sub_nonneg.mpr (F.right_x 0).le
    have a := mul_le_mul_of_nonneg_left (p_y_coarse M).le ra
    have b := mul_le_mul_of_nonneg_right (show (R F).1 - F.b ≤ 1 - F.b by linarith only [r])
      (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have c := mul_le_mul_of_nonneg_left (show F.b - F.P.1 ≤ F.b - σ by linarith only [p_x_floor F])
      (show 0 ≤ (R F).2 from (F.right_mem 0).2.2.1)
    have d := mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr F.bottom_floor)
    have k := mul_lt_mul_of_pos_right k_lower (by norm_num : 0 < σ)
    linarith only [a, b, c, d, k, F.bottom_floor]
  have nz := F.nonzero 4 6 9 (by decide) (by decide) (by decide)
  change sarea F.P (R F) (Z F) ≠ 0 at nz
  rcases nz.lt_or_gt with h | h
  · have pz : InTriangle (Z F) F.B (R F) F.P :=
      ⟨lt_of_lt_of_le (by norm_num : 0 < 3 * σ) (area_bounds M.mesh).br_z,
        by rw [sarea_swap₁₂]; exact neg_pos.mpr h,
        by rw [← sarea_cycle F.P F.B (Z F)]; exact b_right_central F 3 F.p_central⟩
    exact (two_in_fan_impossible F 3 6 4 8 9 cap (by decide) py pz).elim
  · exact h

theorem p_r_x (M : Placement F) : 0 < sarea F.P (R F) (X F) := by
  rw [← sarea_cycle F.P (R F) (X F)]
  apply positive_at_interior M.lower
  · rw [sarea_cycle F.D (R F) (X F)]
    have e : sarea F.D (R F) (X F) = (1 - (R F).2) * (X F).1 - (R F).1 * (1 - (X F).2) := by
      unfold Frame.D ptD sarea; ring
    rw [e]
    have g := coordinates M.mesh
    have y := height_floor F g.x_y_floor (show 0 ≤ (X F).2 from (F.right_mem 1).2.2.1)
    have lo := mul_le_mul (show (9 / 10 : ℝ) ≤ 1 - (R F).2 by linarith only [g.r_height])
      (show (4 / 5 : ℝ) ≤ (X F).1 by linarith only [g.x_large, F.bottom_floor])
      (by norm_num) (sub_nonneg.mpr (show (R F).2 ≤ 1 from (F.right_mem 0).2.2.2))
    have cap := mul_le_mul_of_nonneg_right (show (R F).1 ≤ 1 from (F.right_mem 0).2.1)
      (sub_nonneg.mpr (show (X F).2 ≤ 1 from (F.right_mem 1).2.2.2))
    linarith only [lo, cap, y]
  · rw [sarea_cycle F.B (R F) (X F)]
    linarith only [(area_bounds M.mesh).br_x]
  · exact (occupancies M.mesh).y_br_x.2.1.le

theorem right_height_caps (M : Mesh F) : (X F).2 < 3 / 5 ∧ (Z F).2 < 3 / 5 := by
  have g := coordinates M
  have xt : 4 * σ ≤ (1 - F.b) * (1 - (X F).2) := by linarith only [g.x_bound, g.x_cap]
  have zt : 4 * σ ≤ (1 - F.b) * (1 - (Z F).2) := by linarith only [g.z_bound, g.z_x_cap]
  have bx := mul_le_mul_of_nonneg_right g.w_bounds.2
    (sub_nonneg.mpr (show (X F).2 ≤ 1 from (F.right_mem 1).2.2.2))
  have bz := mul_le_mul_of_nonneg_right g.w_bounds.2
    (sub_nonneg.mpr (show (Z F).2 ≤ 1 from (F.right_mem 3).2.2.2))
  exact ⟨by linarith only [xt, bx], by linarith only [zt, bz]⟩

theorem d_z_x (M : Placement F) : 0 < sarea F.D (Z F) (X F) := by
  exact ((sarea_cycle (Z F) (X F) F.D).trans (sarea_cycle F.D (Z F) (X F))) ▸ M.middle.2.2

theorem p_z_x (M : Placement F) (above : 0 < sarea F.E F.C F.P) : 0 < sarea F.P (Z F) (X F) := by
  have nz := F.nonzero 4 9 7 (by decide) (by decide) (by decide)
  change sarea F.P (Z F) (X F) ≠ 0 at nz
  rcases nz.lt_or_gt with h | h
  · exfalso
    let x := (X F).1
    let y := (X F).2
    let z := (Z F).1
    let a := (Z F).2
    let p := F.P.1
    let A := F.P.2
    let dx := x - z
    let dy := a - y
    let V := dx * (a - A) + (z - p) * dy
    let U := dx * (1 - a) - z * dy
    have g := coordinates M.mesh
    have hx : x ≤ 1 - σ := g.x_cap
    have hz : 5 * σ ≤ z := by
      change 5 * σ ≤ (Z F).1
      linarith only [g.z_bound, g.z_y_floor, F.bottom_floor]
    have dlo : 0 ≤ dx := (sub_pos.mpr (x_separates M.mesh).2).le
    have dhi : dx ≤ 9 / 20 := by unfold dx; linarith only [hx, hz]
    have pz : 0 ≤ z - p := by
      have h : p < 37 / 100 := p_x_coarse M above
      linarith only [h, hz]
    have A_min : (9 / 20 : ℝ) < A := p_y_strong_floor M above
    have a_max : a < 3 / 5 := (right_height_caps M.mesh).2
    have hy_min : (3 / 10 : ℝ) < y := by
      have h := height_floor F g.x_y_floor (show 0 ≤ (X F).2 from (F.right_mem 1).2.2.1)
      change 3 * σ / (1 - σ) ≤ y at h
      linarith only [h]
    have e : V = sarea F.P (X F) (Z F) := by unfold V dx dy x y z a p A sarea; ring
    have v : σ ≤ V := by rw [e]; exact F.signed 4 7 9 (by
      change 0 < sarea F.P (X F) (Z F)
      rw [sarea_swap₂₃]; exact neg_pos.mpr h)
    have eu : U = sarea F.D (Z F) (X F) := by unfold U dx dy x y z a Frame.D ptD sarea; ring
    have u : σ ≤ U := by rw [eu]; exact F.signed 0 9 7 (d_z_x M)
    have dpos : 0 < dy := by
      by_contra! hd
      have k := mul_nonpos_of_nonneg_of_nonpos pz hd
      have b := mul_le_mul_of_nonneg_left (show a - A ≤ (3 / 20 : ℝ) by linarith only [A_min, a_max]) dlo
      change σ ≤ dx * (a - A) + (z - p) * dy at v
      linarith only [v, k, b, dhi]
    have step : 2 * σ ≤ dx * (1 - A) := by
      change σ ≤ dx * (1 - a) - z * dy at u
      change σ ≤ dx * (a - A) + (z - p) * dy at v
      linarith only [u, v, mul_nonneg (show 0 ≤ p from F.p_mem.1) dpos.le]
    have dx_min : (93 / 275 : ℝ) < dx := by
      have h := mul_lt_mul_of_pos_left (show 1 - A < (11 / 20 : ℝ) by linarith only [A_min])
        (sub_pos.mpr (x_separates M.mesh).2)
      change dx * (1 - A) < dx * (11 / 20 : ℝ) at h
      linarith only [step, h]
    have hz' : z < 57 / 100 := by unfold dx at dx_min; linarith only [hx, dx_min]
    have ha' : a < 43 / 100 := by
      by_contra! ha
      have j := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr F.bottom_lt.le)
      have e : F.b + (1 - F.b) * a + σ ≤ z := g.z_bound
      linarith only [e, j, hz', F.bottom_floor]
    have p0 : σ ≤ p := p_x_floor F
    have cap := mul_le_mul (show z - p ≤ (48 / 100 : ℝ) by linarith only [hz', p0])
      (show dy ≤ (13 / 100 : ℝ) by unfold dy; linarith only [ha', hy_min])
      dpos.le (by norm_num)
    have b := mul_nonpos_of_nonneg_of_nonpos dlo (show a - A ≤ 0 by linarith only [A_min, ha'])
    change σ ≤ dx * (a - A) + (z - p) * dy at v
    linarith only [v, cap, b]
  · exact h

theorem right_central_edge (F : Frame) (i : Fin 4)
    (h : (F.right i).2 < 1) {U : Point} (hU : InTriangle U F.D F.B F.C) :
    0 < sarea F.C U (F.right i) := by
  rw [← sarea_cycle F.C U (F.right i), ← sarea_cycle U (F.right i) F.C]
  apply positive_at_interior hU
  · rw [← sarea_cycle (F.right i) F.C F.D, top_formula]
    exact sub_pos.mpr h
  · rw [← sarea_cycle (F.right i) F.C F.B]
    exact (F.right_ccw i).le
  · rw [sarea_self₂₃]

theorem p_x_strong_cap (M : Placement F) (above : 0 < sarea F.E F.C F.P) :
    F.P.1 ≤ 1 - κ * σ := by
  have x : InTriangle (X F) F.P (R F) F.C :=
    ⟨p_r_x M, lt_of_lt_of_le (by norm_num : 0 < σ) (area_bounds M.mesh).rc_x,
      right_central_edge F 1 (below_top F 7 (F.right_mem 1).2.2.2) F.p_central⟩
  have z : InTriangle (Z F) F.P (R F) F.C :=
    ⟨p_r_z M above, lt_of_lt_of_le (by norm_num : 0 < 3 * σ) (area_bounds M.mesh).rc_z,
      right_central_edge F 3 (below_top F 9 (F.right_mem 3).2.2.2) F.p_central⟩
  have cap : sarea F.P (R F) F.C ≤ 1 - F.P.1 := by
    rw [← sarea_cycle F.P (R F) F.C]
    exact upper_x F F.p_mem
  have sub := min_sub F.ordinary_floor ![F.P, R F, F.C, X F, Z F] ![4, 6, 1, 7, 9]
    (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have k := two_ccw (by norm_num : (0 : ℝ) < 93 / 2000) x z sub
  have h := mul_lt_mul_of_pos_right k_lower (by norm_num : 0 < σ)
  linarith only [k, cap, h]

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular
