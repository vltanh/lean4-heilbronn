module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.AnchorGeometry
public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.Placement
public import Heilbronn.Ten.Hulls.TriangleOccupancy

/-!
# Below EC, the lower-fan point forces an occupied quadrilateral
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular

open Nine.CornerFamilies Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)
local notation "K" => (4 + 2 * Real.sqrt (3 : ℝ))

variable {F : Frame}

private def e_b_y_bound (b : ℝ) : ℝ :=
  1 - 3 * σ + σ - (157 / 20) * σ * b / (1 - b) - σ * (1 - 3 * σ) / b

private theorem e_b_y_bound_mono {b : ℝ} (hlo : 0 < b) (hhi : b ≤ 3539 / 20000) :
    e_b_y_bound b ≤ e_b_y_bound (3539 / 20000) := by
  let c : ℝ := 3539 / 20000
  have c0 : 0 < c := by norm_num [c]
  have cw : 0 < 1 - c := by norm_num [c]
  have bw : 0 < 1 - b := by linarith only [hhi]
  have compare : 0 ≤ (1 - 3 * σ) / (c * b) - (157 / 20) / ((1 - c) * (1 - b)) := by
    rw [sub_nonneg, div_le_div_iff₀ (mul_pos cw bw) (mul_pos c0 hlo)]
    unfold c
    linarith only [hhi]
  have e : e_b_y_bound c - e_b_y_bound b =
      σ * (c - b) * ((1 - 3 * σ) / (c * b) - (157 / 20) / ((1 - c) * (1 - b))) := by
    unfold e_b_y_bound
    field_simp [hlo.ne', c0.ne', cw.ne', bw.ne']
    ring
  apply sub_nonneg.mp
  rw [e]
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hhi)) compare

theorem e_b_y_small (M : Mesh F) : sarea F.E F.B (Y F) < 3 * σ := by
  have hL : F.l ≤ 1 - σ / F.b := by
    rw [le_sub_comm, div_le_iff₀ F.bottom_pos]
    simpa only [mul_comm] using F.bq_floor
  have hT : (Y F).2 ≤ 1 - (157 / 20) * σ / (1 - F.b) := by
    rw [le_sub_comm, div_le_iff₀ (sub_pos.mpr F.bottom_lt)]
    simpa only [mul_comm] using right_complement M
  have b₀ := (sub_nonneg.mpr (show σ / F.b ≤ 1 by
    rw [div_le_iff₀ F.bottom_pos, one_mul]
    exact F.bottom_floor))
  have hx := mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr (show F.b ≤ (Y F).1 from (F.right_x 2).le))
  have hx' := mul_le_mul_of_nonneg_left (show (Y F).1 - F.b ≤ 1 - 3 * σ - F.b by
    linarith only [(coordinates M).y_x_cap]) b₀
  have ht := mul_le_mul_of_nonneg_left hT F.bottom_pos.le
  have e : (1 - σ / F.b) * (1 - 3 * σ - F.b) +
      F.b * (1 - (157 / 20) * σ / (1 - F.b)) = e_b_y_bound F.b := by
    unfold e_b_y_bound
    field_simp [F.bottom_pos.ne', (sub_pos.mpr F.bottom_lt).ne']
    ring
  have bound : sarea F.E F.B (Y F) ≤ e_b_y_bound F.b := by
    rw [e_b_formula, ← e]
    linarith only [hx, hx', ht]
  exact (bound.trans (e_b_y_bound_mono F.bottom_pos (b_cap M))).trans_lt (by norm_num [e_b_y_bound])

theorem e_y_p_pos (M : Placement F) : 0 < sarea F.E (Y F) F.P := by
  have nz := F.nonzero 2 8 4 (by decide) (by decide) (by decide)
  change sarea F.E (Y F) F.P ≠ 0 at nz
  rcases nz.lt_or_gt with h | h
  · have p : InTriangle F.P F.E F.B (Y F) := ⟨e_b_central F.p_central F.p_mem, M.lower.2.1, by
      rw [sarea_swap₁₂]; exact neg_pos.mpr h⟩
    exact ((e_b_y_small M.mesh).not_ge (fan_floor F 2 3 8 4 p)).elim
  · exact h

theorem e_r_formula (F : Frame) (U : Point) : sarea F.E (R F) U =
    (R F).1 * U.2 - F.l * ((R F).1 - U.1) - (R F).2 * U.1 := by
  unfold Frame.E ptE sarea
  ring

theorem above_er (M : Mesh F) {U : Point} (hx : 5 * σ ≤ U.1) (hr : U.1 ≤ (R F).1)
    (hy : 279 / 907 ≤ U.2) : 0 < sarea F.E (R F) U := by
  have d := coordinates M
  have r0 : 0 ≤ (R F).1 := (F.right_mem 0).1
  have r1 : (R F).1 ≤ 1 := (F.right_mem 0).2.1
  have a := mul_le_mul_of_nonneg_right (l_cap M).le (sub_nonneg.mpr hr)
  have b := mul_le_mul_of_nonneg_right d.r_height.le (show 0 ≤ U.1 by linarith only [hx])
  have c := mul_le_mul_of_nonneg_left hy r0
  have e := mul_le_mul_of_nonneg_right r1 (by norm_num : (0 : ℝ) ≤ 19 / 40 - 279 / 907)
  rw [e_r_formula]
  linarith only [a, b, c, e, hx]

theorem x_in_e_r_c (M : Mesh F) : InTriangle (X F) F.E (R F) F.C := by
  have d := coordinates M
  refine ⟨above_er M (by linarith only [d.x_large, F.bottom_floor])
    (by linarith only [d.x_cap, d.r_floor, F.bottom_floor]) ?_, ?_, ?_⟩
  · have h := height_floor F d.x_y_floor (show 0 ≤ (X F).2 from (F.right_mem 1).2.2.1)
    linarith only [h]
  · exact (lt_of_lt_of_le (by norm_num : 0 < σ) (area_bounds M).rc_x)
  · rw [sarea_swap₁₂]
    exact neg_pos.mpr (right_below_e_c F 1)

theorem z_in_e_r_c (M : Mesh F) : InTriangle (Z F) F.E (R F) F.C := by
  have d := coordinates M
  refine ⟨above_er M (by linarith only [d.z_bound, d.z_y_floor, F.bottom_floor])
    (by linarith only [d.z_x_cap, d.r_floor, F.bottom_floor]) ?_, ?_, ?_⟩
  · have h := height_floor F d.z_y_floor (show 0 ≤ (Z F).2 from (F.right_mem 3).2.2.1)
    linarith only [h]
  · exact (lt_of_lt_of_le (by norm_num : 0 < 3 * σ) (area_bounds M).rc_z)
  · rw [sarea_swap₁₂]
    exact neg_pos.mpr (right_below_e_c F 3)

private theorem e_r_c_capacity (F : Frame) :
    ¬ (∀ u : Fin 4, InTriangle (![F.P, X F, Y F, Z F] u) F.E (R F) F.C) := by
  intro h
  let g : Fin 7 → Point := sevenConfig F.E (R F) F.C ![F.P, X F, Y F, Z F]
  have hg : σ / 2 ≤ minTriangleArea g := by
    have hm : σ / 2 ≤ minTriangleArea F.vertices := by norm_num; exact F.ordinary_floor
    apply min_sub hm _ ![2, 6, 1, 4, 7, 8, 9] (by decide) (by decide)
    intro i
    fin_cases i <;> rfl
  have low := TriangleOccupancy.fourInteriorPointBound F.E (R F) F.C _ (by norm_num : 0 < σ / 2) h hg
  have cap := triangleArea_le_half_of_mem_unitSquare F.E (R F) F.C
    ⟨by rfl, by norm_num [Frame.E, ptE], F.left_pos.le, F.left_lt.le⟩ (F.right_mem 0)
    (by norm_num [Frame.C, ptC, unitSquare])
  have g := mul_le_mul_of_nonneg_right gamma_lower.le (by norm_num : 0 ≤ σ / 2)
  linarith only [cap, low, g]

theorem y_below_er (M : Placement F) (p_below : sarea F.E F.C F.P < 0) :
    sarea F.E (R F) (Y F) < 0 := by
  have nz := F.nonzero 2 6 8 (by decide) (by decide) (by decide)
  change sarea F.E (R F) (Y F) ≠ 0 at nz
  rcases nz.lt_or_gt with h | h
  · exact h
  have p_above : 0 < sarea F.E (R F) F.P := by
    have e : (Y F).1 * sarea F.E (R F) F.P =
        (R F).1 * sarea F.E (Y F) F.P + F.P.1 * sarea F.E (R F) (Y F) := by
      unfold Frame.E ptE sarea
      ring
    have hp := add_pos_of_pos_of_nonneg (mul_pos ((F.right_x 0).trans' F.bottom_pos) (e_y_p_pos M))
      (mul_nonneg F.p_mem.1 h.le)
    change 0 < (R F).1 * sarea F.E (Y F) F.P + F.P.1 * sarea F.E (R F) (Y F) at hp
    rw [← e] at hp
    exact pos_of_mul_pos_right hp (F.right_mem 2).1
  have p : InTriangle F.P F.E (R F) F.C := ⟨p_above, r_c_central F.p_central, by
    rw [sarea_swap₁₂]; exact neg_pos.mpr p_below⟩
  have y : InTriangle (Y F) F.E (R F) F.C := ⟨h, by linarith only [(area_bounds M.mesh).rc_y], by
    rw [sarea_swap₁₂]; exact neg_pos.mpr (right_below_e_c F 2)⟩
  exact (e_r_c_capacity F (by
    intro i
    fin_cases i
    exacts [p, x_in_e_r_c M.mesh, y, z_in_e_r_c M.mesh])).elim

theorem y_in_e_b_r (M : Placement F) (p_below : sarea F.E F.C F.P < 0) :
    InTriangle (Y F) F.E F.B (R F) :=
  ⟨e_b_right F 2, (occupancies M.mesh).y_br_z.1, by
    rw [sarea_swap₁₂]; exact neg_pos.mpr (y_below_er M p_below)⟩

theorem p_in_e_r_c (M : Placement F) (p_below : sarea F.E F.C F.P < 0) :
    InTriangle F.P F.E (R F) F.C := by
  have nz := F.nonzero 2 6 4 (by decide) (by decide) (by decide)
  change sarea F.E (R F) F.P ≠ 0 at nz
  have p : 0 < sarea F.E (R F) F.P := by
    rcases nz.lt_or_gt with h | h
    · exfalso
      have pk : InTriangle F.P F.E F.B (R F) :=
        ⟨e_b_central F.p_central F.p_mem, b_r_central F.p_central, by
          rw [sarea_swap₁₂]; exact neg_pos.mpr h⟩
      have rb : F.b ≤ (R F).1 := (F.right_x 0).le
      have a := mul_le_mul_of_nonneg_right (l_cap M.mesh).le (sub_nonneg.mpr rb)
      have b := mul_le_mul_of_nonneg_left (coordinates M.mesh).r_height.le F.bottom_pos.le
      have c : (R F).1 ≤ 1 := (F.right_mem 0).2.1
      have low := mul_lt_mul_of_pos_right k_lower (by norm_num : 0 < σ)
      have cap : sarea F.E F.B (R F) < K * σ := by
        rw [e_b_formula]
        linarith only [a, b, c, low, F.bottom_pos]
      exact two_in_fan_impossible F 2 3 6 4 8 cap (by decide) pk (y_in_e_b_r M p_below)
    · exact h
  exact ⟨p, r_c_central F.p_central, by rw [sarea_swap₁₂]; exact neg_pos.mpr p_below⟩

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular
