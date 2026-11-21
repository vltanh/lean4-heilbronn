module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.CentralLine
public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.OneUpper
public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.TwoUpperAnchor
public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.UpperP

/-!
# The final placement constraints in the two-upper cut
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular

open Nine.CornerFamilies Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)
local notation "τ" => ((93073 : ℝ) / 1000000)
local notation "κ" => ((149 : ℝ) / 20)
local notation "K" => (4 + 2 * Real.sqrt (3 : ℝ))

variable {F : Frame}

private def upper_cap (T : ℝ) : ℝ := T + σ - σ * (1 + T) / (1 - 3 * σ - σ * T)

theorem p_y_c_small_two_upper (M : Placement F) (up : κ * σ ≤ 1 - F.l) :
    sarea F.P (Y F) F.C < K * σ := by
  let T := 1 - (Y F).2
  let L := sarea F.D F.B (Y F)
  let Tm : ℝ := 628 / 721
  let C := 1 - 3 * σ - σ * T
  let Cm := 1 - 3 * σ - σ * Tm
  have h0 : 0 ≤ T := sub_nonneg.mpr (F.right_mem 2).2.2.2
  have t1 : T ≤ 1 := by
    have h : 0 ≤ (Y F).2 := (F.right_mem 2).2.2.1
    unfold T
    linarith only [h]
  have l0 : 0 < L := d_b_right F 2
  have h := p_y_c_cap M (show σ ≤ τ by norm_num)
  change sarea F.P (Y F) F.C ≤ T + σ - σ * (2 - (Y F).2) / L at h
  have Lcap : L ≤ C := by
    have e : L = (Y F).1 - F.b * T := d_b_formula _ _
    have a := mul_le_mul_of_nonneg_right F.bottom_floor h0
    unfold C
    linarith only [e, (coordinates M.mesh).y_x_cap, a]
  have C0 := l0.trans_le Lcap
  have a := div_le_div_of_nonneg_left (show 0 ≤ σ * (2 - (Y F).2) by
    exact mul_nonneg (by norm_num) (show 0 ≤ 2 - (Y F).2 by
      have hy : (Y F).2 ≤ 1 := (F.right_mem 2).2.2.2
      linarith only [hy])) l0 Lcap
  have y_eq : 2 - (Y F).2 = 1 + T := by unfold T; ring
  rw [y_eq] at h a
  have cap : sarea F.P (Y F) F.C ≤ upper_cap T := by
    unfold upper_cap
    change _ ≤ T + σ - σ * (1 + T) / C
    linarith only [a, h]
  have tb : T ≤ Tm := by
    have t := mul_le_mul_of_nonneg_right (coordinates M.mesh).y_x_cap
      (show 0 ≤ (Y F).2 from (F.right_mem 2).2.2.1)
    unfold T Tm
    linarith only [t, y_product M up]
  have C_half : (1 / 2 : ℝ) ≤ C := by unfold C; linarith only [t1]
  have Cm_half : (1 / 2 : ℝ) ≤ Cm := by norm_num [Cm, Tm]
  have Cm0 : 0 < Cm := lt_of_lt_of_le (by norm_num) Cm_half
  have cmp : 0 ≤ 1 - σ * (1 - 2 * σ) / (C * Cm) := by
    rw [sub_nonneg, div_le_iff₀ (mul_pos C0 Cm0), one_mul]
    have k := mul_le_mul C_half Cm_half (by norm_num : 0 ≤ (1 / 2 : ℝ)) C0.le
    linarith only [k]
  have e : upper_cap Tm - upper_cap T = (Tm - T) * (1 - σ * (1 - 2 * σ) / (C * Cm)) := by
    unfold upper_cap
    change Tm + σ - σ * (1 + Tm) / Cm - (T + σ - σ * (1 + T) / C) = _
    field_simp [C0.ne', Cm0.ne']
    unfold C Cm
    ring
  have p := cap.trans (sub_nonneg.mp (e.symm ▸ mul_nonneg (sub_nonneg.mpr tb) cmp))
  norm_num [upper_cap, Tm] at p
  have k := mul_lt_mul_of_pos_right k_lower (by norm_num : 0 < σ)
  linarith only [p, k]

theorem central_at_C (M : Placement F) (up : κ * σ ≤ 1 - F.l) : sarea F.P F.Q F.C < 0 := by
  have nz := F.nonzero 4 5 1 (by decide) (by decide) (by decide)
  change sarea F.P F.Q F.C ≠ 0 at nz
  rcases nz.lt_or_gt with h | h
  · exact h
  have q : InTriangle F.Q F.P (Y F) F.C :=
    ⟨by rw [sarea_swap₂₃ F.P F.Q]; exact neg_pos.mpr (central_at_Y M),
      central_y_c M.mesh F.q_central, by rwa [← sarea_cycle F.C F.P F.Q]⟩
  exact (two_in_fan_impossible F 4 8 1 5 9 (p_y_c_small_two_upper M up) (by decide) q (z_in_p_y_c M)).elim

theorem p_y_strong_cap (M : Placement F) (up : κ * σ ≤ 1 - F.l) : F.P.2 ≤ 1 - 3 * σ := by
  have q : InTriangle F.Q F.D F.P F.C := ⟨by rw [← sarea_cycle F.D F.P F.Q]; exact central_at_D M,
    by rw [sarea_swap₂₃]; exact neg_pos.mpr (central_at_C M up), F.q_central.2.2⟩
  have a := fan_floor F 0 4 1 5 q
  change 3 * σ ≤ sarea F.D F.P F.C at a
  rw [sarea_cycle F.C F.D F.P, top_formula] at a
  linarith only [a]

theorem e_right_p (F : Frame) (i : Fin 4) (above : 0 < sarea F.E F.C F.P) :
    0 < sarea F.E (F.right i) F.P := by
  have e : sarea F.E (F.right i) F.P =
      (F.right i).1 * sarea F.E F.C F.P - F.P.1 * sarea F.E F.C (F.right i) := by
    unfold Frame.E Frame.C ptE ptC sarea
    ring
  rw [e]
  exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos F.p_mem.1 (right_below_e_c F i).le)
    (mul_pos ((F.right_x i).trans' F.bottom_pos) above))

theorem left_contact_cap_two_upper (M : Placement F) (above : 0 < sarea F.E F.C F.P)
    (up : κ * σ ≤ 1 - F.l) : F.l ≤ 1 - κ * σ / (1 - σ) := by
  have pd : 0 < sarea (X F) F.D F.P := by
    apply positive_at_interior (inTri_rot M.lower)
    · rw [← sarea_cycle (X F) F.D F.B]; exact d_b_right F 1
    · rw [← sarea_cycle (X F) F.D (Y F)]; exact (d_y_x_pos M.mesh).le
    · rw [sarea_self₂₃]
  have pince : InTriangle F.P F.D F.E (X F) := ⟨d_e_central F.p_central F.p_mem, e_right_p F 1 above, pd⟩
  have zinc : InTriangle (Z F) F.D F.E (X F) :=
    ⟨by rw [d_e_formula]; exact mul_pos (sub_pos.mpr F.left_lt) ((F.right_x 3).trans' F.bottom_pos),
      by rw [sarea_swap₂₃]; exact neg_pos.mpr (e_z_x_neg M up), M.middle.2.2⟩
  have h := fine_two_floor F 0 2 7 4 9 (by decide) pince zinc
  change K * τ ≤ sarea F.D F.E (X F) at h
  rw [d_e_formula] at h
  have t := mul_le_mul k_lower.le (show σ ≤ τ by norm_num) (by norm_num : 0 ≤ σ) (by positivity : 0 ≤ K)
  have tc := mul_le_mul_of_nonneg_left (coordinates M.mesh).x_cap (sub_nonneg.mpr F.left_lt.le)
  rw [le_sub_comm, div_le_iff₀ (by norm_num : 0 < 1 - σ)]
  linarith only [h, t, tc]

theorem d_r_p_neg (M : Placement F) : sarea F.D (R F) F.P < 0 := by
  rw [← neg_pos, ← sarea_swap₁₂]
  apply positive_at_interior (inTri_rot M.lower)
  · rw [← sarea_cycle (R F) F.D F.B]
    exact d_b_right F 0
  · rw [sarea_swap₁₂]
    have ex : sarea F.D (R F) (Y F) =
        (1 - (R F).2) * (Y F).1 - (R F).1 * (1 - (Y F).2) := by
      unfold Frame.D ptD sarea; ring
    rw [ex]
    have g := coordinates M.mesh
    have a := mul_le_mul_of_nonneg_right
      (show 1 - (R F).2 ≤ 1 by have r : 0 ≤ (R F).2 := (F.right_mem 0).2.2.1; linarith only [r])
      (show 0 ≤ (Y F).1 from (F.right_mem 2).1)
    have b := mul_le_mul (show (177 / 20 + 1 : ℝ) * σ ≤ (R F).1 by linarith only [g.r_floor, F.bottom_floor])
      (show (4 / 5 : ℝ) ≤ 1 - (Y F).2 by linarith only [g.y_height])
      (by norm_num) (show 0 ≤ (R F).1 from (F.right_mem 0).1)
    linarith only [a, b, g.y_x_cap]
  · rw [sarea_self₂₃]

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular
