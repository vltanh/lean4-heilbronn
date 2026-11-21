module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.OneUpperGeometry
public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.FanCaps

/-!
# The one-upper cut and its rational separator
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular

open Nine.TypeII

local notation "τ" => ((93073 : ℝ) / 1000000)
local notation "K" => (4 + 2 * Real.sqrt (3 : ℝ))
local notation "u₀" => (1 - 3 * τ)
local notation "b₀" => ((327 : ℝ) / 2500)

variable {F : Frame}

theorem fine_coordinates (M : Mesh F) :
    (Y F).1 ≤ u₀ ∧ τ ≤ (1 - F.b) * (Y F).2 ∧ τ ≤ F.b * (1 - F.l) := by
  have hy := fine_fan_floor F 6 1 8 7 (occupancies M).x_rc_y
  have ty := fine_signed F 3 6 8 (occupancies M).y_br_z.1
  have dy := fine_signed F 0 2 3 F.dEB
  change 3 * τ ≤ sarea (R F) F.C (Y F) at hy
  change τ ≤ sarea F.B (R F) (Y F) at ty
  change τ ≤ sarea F.D F.E F.B at dy
  have e : sarea F.D F.E F.B = F.b * (1 - F.l) := by unfold Frame.D Frame.E Frame.B ptD ptE ptB sarea; ring
  rw [e] at dy
  have a := hy.trans (upper_x F (F.right_mem 2))
  exact ⟨by linarith only [a], ty.trans (lower_y F (i := 2)), dy⟩

private def t_cap (b : ℝ) : ℝ := 1 - τ / (1 - b)

private def e_y_c_bound (b : ℝ) : ℝ := t_cap b - 3 * τ ^ 2 / b

private def p_y_c_bound (T b : ℝ) : ℝ := T + τ - τ * (1 + T) / (u₀ - b * T)

private theorem y_height_fine (M : Mesh F) : 1 - (Y F).2 ≤ t_cap F.b := by
  have h := (fine_coordinates M).2.1
  unfold t_cap
  have u : τ / (1 - F.b) ≤ (Y F).2 := by
    rw [div_le_iff₀ (sub_pos.mpr F.bottom_lt)]
    simpa only [mul_comm] using h
  linarith only [u]

private theorem e_y_c_cap (M : Mesh F) : sarea F.E (Y F) F.C ≤ e_y_c_bound F.b := by
  have h := fine_coordinates M
  have e : sarea F.E (Y F) F.C = 1 - (Y F).2 - (1 - F.l) * (1 - (Y F).1) := by
    rw [sarea_swap₂₃ F.E F.C, e_c_formula]
    ring
  have l : τ / F.b ≤ 1 - F.l := by
    rw [div_le_iff₀ F.bottom_pos]
    simpa only [mul_comm] using h.2.2
  have a := mul_le_mul l (show 3 * τ ≤ 1 - (Y F).1 by linarith only [h.1])
    (by norm_num : 0 ≤ 3 * τ) (sub_nonneg.mpr F.left_lt.le)
  rw [e]
  unfold e_y_c_bound
  have x : τ / F.b * (3 * τ) = 3 * τ ^ 2 / F.b := by ring
  linarith only [a, x, y_height_fine M]

private theorem e_y_c_at_cut (hb : 0 < F.b) (hb' : F.b ≤ b₀) :
    e_y_c_bound F.b ≤ e_y_c_bound b₀ := by
  have c0 : 0 < b₀ := by norm_num
  have cw : 0 < 1 - b₀ := by norm_num
  have bw : 0 < 1 - F.b := by linarith only [hb']
  have q : 0 ≤ (3 * τ) / (F.b * b₀) - 1 / ((1 - F.b) * (1 - b₀)) := by
    rw [sub_nonneg, div_le_div_iff₀ (mul_pos bw cw) (mul_pos hb c0)]
    linarith only [hb']
  have e : e_y_c_bound b₀ - e_y_c_bound F.b =
      τ * (b₀ - F.b) * ((3 * τ) / (F.b * b₀) - 1 / ((1 - F.b) * (1 - b₀))) := by
    unfold e_y_c_bound t_cap
    field_simp [hb.ne', c0.ne', bw.ne', cw.ne']
    ring
  apply sub_nonneg.mp
  rw [e]
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hb')) q

theorem p_y_c_cap (M : Placement F) {s : ℝ} (hs : s ≤ τ) :
    sarea F.P (Y F) F.C ≤ 1 - (Y F).2 + s -
      s * (2 - (Y F).2) / sarea F.D F.B (Y F) := by
  let T := 1 - (Y F).2
  let L := sarea F.D F.B (Y F)
  change sarea F.P (Y F) F.C ≤ T + s - s * (2 - (Y F).2) / L
  have e : L * sarea F.P (Y F) F.C =
      sarea F.B (Y F) F.P * T + sarea (Y F) F.D F.P * (L - (Y F).2) := by
    unfold L T Frame.D Frame.B Frame.C ptD ptB ptC sarea
    ring
  have hsum := sarea_add_sarea_add_sarea F.D F.B (Y F) F.P
  change sarea F.D F.B F.P + sarea F.B (Y F) F.P + sarea (Y F) F.D F.P = L at hsum
  have total : L * T = (sarea F.D F.B F.P + sarea F.B (Y F) F.P + sarea (Y F) F.D F.P) * T := by rw [hsum]
  have hD := hs.trans (fine_signed F 0 3 4 M.lower.1)
  have hY := hs.trans (fine_signed F 8 0 4 M.lower.2.2)
  change s ≤ sarea F.D F.B F.P at hD
  change s ≤ sarea (Y F) F.D F.P at hY
  have t0 : 0 ≤ T := sub_nonneg.mpr (F.right_mem 2).2.2.2
  have l0 : 0 < L := d_b_right F 2
  have l1 : L ≤ 602053 / 907000 := fan_lower_cap M.mesh
  have h1 := mul_le_mul_of_nonneg_right hD t0
  have h2 := mul_le_mul_of_nonneg_right hY (show 0 ≤ 1 - L by linarith only [l1])
  have cap : L * sarea F.P (Y F) F.C ≤ (T + s) * L - s * (2 - (Y F).2) := by
    unfold T at *
    linarith only [e, total, h1, h2]
  have el : L * (T + s - s * (2 - (Y F).2) / L) = (T + s) * L - s * (2 - (Y F).2) := by
    field_simp [l0.ne']
  exact le_of_mul_le_mul_left (el ▸ cap) l0

private theorem p_y_c_at_cut (M : Placement F) (hb : b₀ ≤ F.b) :
    sarea F.P (Y F) F.C ≤ p_y_c_bound (t_cap b₀) b₀ := by
  let T := 1 - (Y F).2
  let L := sarea F.D F.B (Y F)
  let C := u₀ - b₀ * T
  let Tmax := t_cap b₀
  let Cmax := u₀ - b₀ * Tmax
  have t0 : 0 ≤ T := sub_nonneg.mpr (F.right_mem 2).2.2.2
  have t1 : T ≤ 1 := by
    have a : 0 ≤ (Y F).2 := (F.right_mem 2).2.2.1
    unfold T
    linarith only [a]
  have l0 : 0 < L := d_b_right F 2
  have l_cap : L ≤ C := by
    have e : L = (Y F).1 - F.b * T := d_b_formula _ _
    unfold C
    linarith only [e, (fine_coordinates M.mesh).1, mul_le_mul_of_nonneg_right hb t0]
  have c0 := l0.trans_le l_cap
  have h := p_y_c_cap M (le_refl τ)
  change sarea F.P (Y F) F.C ≤ T + τ - τ * (2 - (Y F).2) / L at h
  have a := div_le_div_of_nonneg_left (show 0 ≤ τ * (2 - (Y F).2) by
    exact mul_nonneg (by norm_num) (show 0 ≤ 2 - (Y F).2 by
      have y : (Y F).2 ≤ 1 := (F.right_mem 2).2.2.2
      linarith only [y])) l0 l_cap
  have y_eq : 2 - (Y F).2 = 1 + T := by unfold T; ring
  rw [y_eq] at h a
  have cap : sarea F.P (Y F) F.C ≤ p_y_c_bound T b₀ := by
    unfold p_y_c_bound
    change _ ≤ T + τ - τ * (1 + T) / C
    linarith only [a, h]
  have Tup : T ≤ Tmax := by
    have y0 : 0 ≤ (Y F).2 := (F.right_mem 2).2.2.1
    have h := mul_le_mul_of_nonneg_right (show 1 - F.b ≤ 1 - b₀ by linarith only [hb]) y0
    have q : τ / (1 - b₀) ≤ (Y F).2 := by
      rw [div_le_iff₀ (by norm_num : 0 < 1 - b₀)]
      linarith only [h, (fine_coordinates M.mesh).2.1]
    unfold T Tmax t_cap
    linarith only [q]
  have cm0 : 0 < Cmax := by norm_num [Cmax, Tmax, t_cap]
  have h1 : (1 / 2 : ℝ) ≤ C := by unfold C; linarith only [t1]
  have h2 : (1 / 2 : ℝ) ≤ Cmax := by norm_num [Cmax, Tmax, t_cap]
  have step : 0 ≤ 1 - τ * (u₀ + b₀) / (C * Cmax) := by
    rw [sub_nonneg, div_le_iff₀ (mul_pos c0 cm0), one_mul]
    have k := mul_le_mul h1 h2 (by norm_num : 0 ≤ (1 / 2 : ℝ)) c0.le
    linarith only [k]
  have e : p_y_c_bound Tmax b₀ - p_y_c_bound T b₀ =
      (Tmax - T) * (1 - τ * (u₀ + b₀) / (C * Cmax)) := by
    unfold p_y_c_bound
    change Tmax + τ - τ * (1 + Tmax) / Cmax - (T + τ - τ * (1 + T) / C) = _
    field_simp [c0.ne', cm0.ne']
    unfold C Cmax
    ring
  exact cap.trans (sub_nonneg.mp (e.symm ▸ mul_nonneg (sub_nonneg.mpr Tup) step))

/-- The opposite-side EC cut contradicts the two occupied-triangle bounds. -/
theorem one_upper_exclusion (M : Placement F) (above : 0 < sarea F.E F.C F.P)
    (below : sarea F.E F.C F.Q < 0) : False := by
  have k : (933 / 125 : ℝ) < K := by
    have h : (433 / 250 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith only [h]
  have g := mul_lt_mul_of_pos_right k (by norm_num : 0 < τ)
  rcases le_total F.b b₀ with h | h
  · have up := (e_y_c_cap M.mesh).trans (e_y_c_at_cut F.bottom_pos h)
    have low := fine_two_floor F 2 8 1 5 9 (by decide) (q_in_e_y_c M below) (z_in_e_y_c M)
    change K * τ ≤ sarea F.E (Y F) F.C at low
    norm_num [e_y_c_bound, t_cap] at up
    linarith only [up, low, g]
  · have up := p_y_c_at_cut M h
    have low := fine_two_floor F 4 8 1 5 9 (by decide) (q_in_p_y_c M above below) (z_in_p_y_c M)
    change K * τ ≤ sarea F.P (Y F) F.C at low
    norm_num [p_y_c_bound, t_cap] at up
    linarith only [up, low, g]

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular
