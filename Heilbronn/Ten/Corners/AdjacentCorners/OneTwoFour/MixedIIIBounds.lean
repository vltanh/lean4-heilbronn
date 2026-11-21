module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.MixedIIIGeometry

/-!
# Rational coordinate bounds for the II+III pair
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.MixedIII

open Nine.TypeII (hsA hsE hsH hsF ptB ptC ptD ptE)
open Nine.OppositeCorners

local notation "σ" => ((93 : ℝ) / 1000)
local notation "t₀" => ((31 : ℝ) / 299)

variable {F : Frame} {S : Support F} {N : Normal S} (M : PhysicalPair N true)

theorem n_h_bounds (M : PhysicalPair N true) :
    4 * S.normalized_threshold < N.h ∧ N.h < 628 / 1000 := by
  have f := M.model.require_large_h
  rw [h_eq M] at f
  have low := mul_lt_mul_of_pos_left (show N.f < 1 / 4 by linarith only [f]) N.h0
  obtain ⟨-, -, -, -, -, -, -, anchor⟩ := anchor_area_bounds M.model.h M.model.f _
    M.model.h0 M.model.h1 M.model.f0 M.model.f1 M.model.t_pos M.model.P M.model.p_mem M.model.p_floor
  rw [h_eq M, f_eq M] at anchor
  have p := mul_le_mul_of_nonneg_right M.model.h_small.le (sub_nonneg.mpr N.h1.le)
  have q := M.model.require_hf
  rw [f_eq M] at q
  exact ⟨by linarith only [low, anchor], by linarith only [p, q, M.model.lower]⟩

theorem r_minus_b (S : Support F) : S.area ≤ S.apex.1 - F.b := by
  have a := F.right_area S.apex
  change S.area = _ at a
  linarith only [a, mul_nonneg (sub_nonneg.mpr F.bottom_lt.le) S.apex_square.2.2.1]

theorem h_bounds (M : PhysicalPair N true) :
    ((475 / 1000 : ℝ) < S.H.1 ∧ S.H.1 < 685 / 1000) ∧
      (0 ≤ S.H.2 ∧ S.H.2 < 35 / 1000) := by
  have h := n_h_bounds M
  have hr := mul_le_mul_of_nonneg_left (r_minus_b S) N.h0.le
  have h₁ := mul_lt_mul_of_pos_right h.1 S.area_pos
  rw [mul_assoc, M.threshold_area] at h₁
  have a_up := mul_le_mul_of_nonneg_left (show S.apex.1 - F.b ≤ 1 - F.b by
    linarith only [S.apex_square.2.1]) N.h0.le
  have a_up' := mul_le_mul_of_nonneg_right h.2.le (sub_nonneg.mpr F.bottom_lt.le)
  have k := mul_le_mul h.2.le M.apex_height_small.le S.apex_square.2.2.1 (by norm_num)
  rw [N.lower_coords.1, N.lower_coords.2]
  exact ⟨⟨by linarith only [N.bottom_large, hr, h₁], by linarith only [M.bottom_small, a_up, a_up']⟩,
    mul_nonneg N.h0.le S.apex_square.2.2.1, k.trans_lt (by norm_num)⟩

theorem g_bounds (M : PhysicalPair N true) :
    ((951 / 1000 : ℝ) < S.G.1 ∧ S.G.1 ≤ 1) ∧
      ((165 / 1000 : ℝ) < S.G.2 ∧ S.G.2 < 296 / 1000) := by
  have h := M.model.h_small
  have j := M.model.require_large_h
  rw [h_eq M] at h j
  have xd := mul_nonneg N.f0.le (sub_nonneg.mpr S.apex_square.2.1)
  have yd := mul_nonneg (sub_nonneg.mpr N.f1.le) S.apex_square.2.2.1
  have yu := mul_le_mul M.model.h_small.le M.apex_height_small.le S.apex_square.2.2.1 (by norm_num)
  rw [h_eq M] at yu
  have xc := N.upper_coords.1
  have yc := N.upper_coords.2
  exact ⟨⟨by linarith only [xc, xd, N.bottom_large, r_minus_b S, M.min_area],
    (F.right_mem (S.r 1)).2.1⟩, ⟨by linarith only [yc, yd, h], by linarith only [yc, yu, j]⟩⟩

theorem l_bounds (M : PhysicalPair N true) : (15 / 100 : ℝ) < F.l ∧ F.l < 39 / 100 := by
  have h := Normal.E_B_H_floor (S := S)
  unfold Frame.E Frame.B ptE ptB sarea at h
  have ha := mul_le_mul_of_nonneg_left (show S.H.1 - F.b ≤ (582 / 1000 : ℝ) by
    linarith only [(h_bounds M).1.2, N.bottom_large]) F.left_pos.le
  have hb := mul_le_mul M.bottom_small.le (h_bounds M).2.2.le (h_bounds M).2.1 (by norm_num)
  have hc := mul_le_mul_of_nonneg_right M.bottom_small.le (sub_nonneg.mpr F.left_lt.le)
  exact ⟨by linarith only [h, ha, hb], by linarith only [hc, F.bq_floor]⟩

theorem cp_clearance : σ ≤ (1 - S.G.2) * (1 - M.P.1) - (1 - S.G.1) * (1 - M.P.2) := by
  have h := M.signed 5 1 6 (p_chg M).2.2
  change σ ≤ sarea S.G F.C M.P at h
  unfold Frame.C ptC sarea at h
  linarith only [h]

theorem cq_clearance : 3 * σ ≤ (1 - S.G.2) * (1 - M.Q.1) - (1 - S.G.1) * (1 - M.Q.2) := by
  have h := M.fan_floor 1 7 5 6 (p_cqg M)
  change 3 * σ ≤ sarea F.C M.Q S.G at h
  unfold Frame.C ptC sarea at h
  linarith only [h]

theorem expand_p :
    M.P.1 = S.apex.1 - (S.apex.1 - F.b) * M.model.P.1 +
      (1 - S.apex.1) * (1 - M.model.P.2) ∧
      M.P.2 = 1 - M.model.P.1 - (1 - S.apex.2) * (M.model.P.2 - M.model.P.1) := by
  have x := congrArg Prod.snd (p_map M)
  have y := congrArg Prod.fst (p_map M)
  change 1 - (S.map M.P).1 = M.model.P.2 at x
  change 1 - (S.map M.P).2 = M.model.P.1 at y
  have x' : (S.map M.P).1 = 1 - M.model.P.2 := by linarith only [x]
  have y' : (S.map M.P).2 = 1 - M.model.P.1 := by linarith only [y]
  have hx := (S.map_physical M.P).1
  have hy := (S.map_physical M.P).2
  rw [x', y'] at hx hy
  exact ⟨by linarith only [hx], by linarith only [hy]⟩

theorem p_bounds :
    ((798 / 1000 : ℝ) < M.P.1 ∧ M.P.1 < 889 / 1000) ∧
      ((165 / 1000 : ℝ) < M.P.2 ∧ M.P.2 < 6 / 10) := by
  have X := M.model.x_small M.model.placement
  have Y := M.model.y_small M.model.placement
  have depth := M.model.placement.p_depth
  have p_eq := expand_p M
  have r0 : 0 ≤ S.apex.1 - F.b := S.area_pos.le.trans (r_minus_b S)
  have step := mul_le_mul_of_nonneg_left (show 82 / 100 ≤ 1 - M.model.P.1 by linarith only [X]) r0
  have step' := mul_le_mul_of_nonneg_left (r_minus_b S) (by norm_num : 0 ≤ (82 / 100 : ℝ))
  have cap := mul_nonneg (sub_nonneg.mpr S.apex_square.2.1)
    (sub_nonneg.mpr M.model.p_mem.2.2)
  have rho := mul_nonneg S.apex_square.2.2.1 (show 0 ≤ M.model.P.2 - M.model.P.1 by
    linarith only [depth, M.model.t_pos])
  have t := M.model.lower
  obtain ⟨-, anchor, -, -, -, -, -, -⟩ := anchor_area_bounds M.model.h M.model.f _
    M.model.h0 M.model.h1 M.model.f0 M.model.f1 M.model.t_pos M.model.P M.model.p_mem M.model.p_floor
  have g := mul_le_mul_of_nonneg_right M.model.h_small.le M.model.p_mem.1
  have zp : (3 / 10 : ℝ) ≤ M.model.P.2 - M.model.P.1 := by linarith only [depth, t]
  have fy := mul_le_mul (show (945 / 1000 : ℝ) ≤ 1 - S.apex.2 by linarith only [M.apex_height_small])
    zp (by norm_num) (sub_nonneg.mpr S.apex_square.2.2.2)
  have zx : (12 / 100 : ℝ) < M.model.P.1 := by linarith only [t, anchor, g]
  have c := cp_clearance M
  have p1 : M.P.1 ≤ 1 := (F.right_mem M.p).2.1
  have p2 : M.P.2 ≤ 1 := (F.right_mem M.p).2.2.2
  have m := mul_le_mul_of_nonneg_right (show 1 - S.G.2 ≤ (835 / 1000 : ℝ) by
    linarith only [(g_bounds M).2.1]) (sub_nonneg.mpr p1)
  have n := mul_nonneg (sub_nonneg.mpr (g_bounds M).1.2) (sub_nonneg.mpr p2)
  exact ⟨⟨by linarith only [p_eq.1, step, step', cap, M.min_area, N.bottom_large],
    by linarith only [c, m, n]⟩,
    ⟨by linarith only [p_eq.2, Y, M.model.h_small, rho], by linarith only [p_eq.2, zx, fy]⟩⟩

theorem q_bounds :
    ((33 / 100 : ℝ) < M.Q.1 ∧ M.Q.1 < 666 / 1000) ∧
      ((165 / 1000 : ℝ) < M.Q.2 ∧ M.Q.2 < 555 / 1000) := by
  have eq := congrArg Prod.snd (q_map M)
  change 1 - (S.map M.Q).1 = M.model.Q.2 at eq
  have q_x : (S.map M.Q).1 = 1 - M.model.Q.2 := by linarith only [eq]
  obtain ⟨-, -, anchor, -, -, -, -, -⟩ := anchor_area_bounds M.model.h M.model.f _
    M.model.h0 M.model.h1 M.model.f0 M.model.f1 M.model.t_pos M.model.Q M.model.q_mem M.model.q_floor
  rw [f_eq M, ← q_x] at anchor
  have a : S.normalized_threshold ≤ N.h * (S.map M.Q).1 := by linarith only [anchor]
  have qi : S.map M.Q ∈ halfSquare := by
    rw [← (rho_symmetry N.h N.f (S.map M.Q) (S.map M.P) (S.map M.Q)).1, q_map M]
    exact M.model.q_mem
  have c := mul_le_mul_of_nonneg_right (n_h_bounds M).2.le qi.1
  have vy := (S.map_physical M.Q).2
  have nz := mul_nonneg S.apex_square.2.2.1 (sub_nonneg.mpr qi.2.1)
  have v : (165 / 1000 : ℝ) < M.Q.2 := by linarith only [a, c, vy, nz, M.model.lower]
  have cb := M.signed 1 3 7 (F.right_ccw M.q)
  change σ ≤ sarea F.C F.B M.Q at cb
  rw [F.right_area] at cb
  have bb : (848 / 1000 : ℝ) ≤ 1 - F.b := by linarith only [M.bottom_small]
  have uv := mul_le_mul bb v.le (by norm_num : 0 ≤ (165 / 1000 : ℝ))
    (sub_nonneg.mpr F.bottom_lt.le)
  have vu := mul_le_mul_of_nonneg_right bb (show 0 ≤ M.Q.2 from (F.right_mem M.q).2.2.1)
  have c₀ := cq_clearance M
  have u1 : M.Q.1 ≤ 1 := (F.right_mem M.q).2.1
  have v1 : M.Q.2 ≤ 1 := (F.right_mem M.q).2.2.2
  have m := mul_le_mul_of_nonneg_right (show 1 - S.G.2 ≤ (835 / 1000 : ℝ) by
    linarith only [(g_bounds M).2.1]) (sub_nonneg.mpr u1)
  have n := mul_nonneg (sub_nonneg.mpr (g_bounds M).1.2) (sub_nonneg.mpr v1)
  have u : M.Q.1 < 666 / 1000 := by linarith only [c₀, m, n]
  exact ⟨⟨by linarith only [cb, uv, N.bottom_large], u⟩, ⟨v, by linarith only [cb, vu, N.bottom_large, u]⟩⟩

theorem right_gap : (19 / 100 : ℝ) < M.P.1 - M.Q.1 := by
  have h := sarea_add_sarea_add_sarea F.C M.Q S.G M.P
  have a := M.signed 1 7 6 (p_cqg M).1
  have b := M.signed 7 5 6 (p_cqg M).2.1
  change σ ≤ sarea F.C M.Q M.P at a
  change σ ≤ sarea M.Q S.G M.P at b
  have k : sarea F.C M.Q S.G - sarea S.G F.C M.P =
      (1 - S.G.2) * (M.P.1 - M.Q.1) - (1 - S.G.1) * (M.P.2 - M.Q.2) := by
    unfold Frame.C ptC sarea
    ring
  by_contra! hn
  have g0 : 0 ≤ 1 - S.G.2 := sub_nonneg.mpr (F.right_mem (S.r 1)).2.2.2
  have eq := mul_le_mul_of_nonneg_left hn g0
  have cap := mul_le_mul_of_nonneg_right (show 1 - S.G.2 ≤ (835 / 1000 : ℝ) by
    linarith only [(g_bounds M).2.1]) (by norm_num : 0 ≤ (19 / 100 : ℝ))
  have y := mul_le_mul_of_nonneg_left
    (show -((435 : ℝ) / 1000) ≤ M.P.2 - M.Q.2 by linarith only [(p_bounds M).2.1, (q_bounds M).2.2])
    (sub_nonneg.mpr (g_bounds M).1.2)
  have z := mul_le_mul_of_nonneg_right (show 1 - S.G.1 ≤ (49 / 1000 : ℝ) by
    linarith only [(g_bounds M).1.1]) (by norm_num : 0 ≤ (435 / 1000 : ℝ))
  linarith only [h, a, b, k, eq, cap, y, z]

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.MixedIII
