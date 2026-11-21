module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.MixedPair

/-!
# Common scalar bounds for the surviving mixed orientation
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.MixedPair

open Nine.OppositeCorners

local notation "t₀" => ((31 : ℝ) / 299)

variable {t : ℝ} (M : MixedPair t)

theorem parameter_quadratic : M.h ^ 2 - (1 + 2 * t) * M.h + 3 * t ≤ 0 := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := anchor_area_bounds M.h M.f t M.h0 M.h1 M.f0 M.f1
    M.t_pos M.P M.p_mem M.p_floor
  have a := mul_le_mul_of_nonneg_right M.require_hf (sub_nonneg.mpr M.h1.le)
  have b := mul_le_mul_of_nonneg_right h M.h0.le
  linarith only [a, b]

theorem h_small : M.h < 167 / 200 := by
  by_contra! hn
  let a : ℝ := 167 / 200
  have g := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ M.h + a - 1 - 2 * t₀ by unfold a; linarith only [hn])
  have j := mul_le_mul_of_nonneg_right M.lower (show 0 ≤ 3 - 2 * M.h by linarith only [M.h1])
  have e : 0 < a ^ 2 - (1 + 2 * t₀) * a + 3 * t₀ := by norm_num [a]
  linarith only [M.parameter_quadratic, g, j, e]

theorem t_upper (M : MixedPair t) : t ≤ 1780 / 16241 := by
  by_contra! hn
  let v : ℝ := 1780 / 16241
  let a : ℝ := 89 / 109
  have x : a ≤ M.h := by unfold a; linarith only [hn, M.h_floor]
  have h := mul_nonneg (sub_nonneg.mpr x) (show 0 ≤ M.h + a - 1 - 2 * v by unfold a v at *; linarith only [x])
  have eq : a ^ 2 - (1 + 2 * v) * a + 3 * v = 0 := by norm_num [a, v]
  have t0 : v < t := hn
  have j := mul_lt_mul_of_pos_right t0 (show 0 < 3 - 2 * M.h by linarith only [M.h1])
  linarith only [M.parameter_quadratic, h, eq, j]

theorem depth_lt_h : M.P.2 - M.P.1 < M.h := by
  have e := (lineL_lineK_lineN_eq M.h M.f M.P).2.1
  have a := M.p_cell.2.1
  rw [e] at a
  linarith only [a, mul_nonneg M.h0.le M.p_mem.1]

theorem x_small (K : PairPlacement M) : M.P.1 < 18 / 100 := by
  by_contra! hn
  let u := M.P.2 - M.P.1 - t
  let v := M.h * (1 - M.P.1) - t
  have δ : 0 < M.h * (1 - M.P.1) - (M.P.2 - M.P.1) := by
    rw [← (lineL_lineK_lineN_eq M.h M.f M.P).2.1]
    exact M.p_cell.2.1
  have u0 : 0 ≤ u := by linarith only [K.p_depth, M.t_pos]
  have v0 : 0 ≤ v := by unfold v u at *; linarith only [u0, δ]
  have H : (49 / 400 : ℝ) * M.h ≤ t := by linarith only [M.h_small, M.lower]
  have hv : v ≤ (279 / 400 : ℝ) * M.h := by
    have j := mul_le_mul_of_nonneg_left (show 1 - M.P.1 ≤ (82 / 100 : ℝ) by linarith only [hn]) M.h0.le
    unfold v
    linarith only [H, j]
  have K' := K.weighted
  rw [(lineL_lineK_lineN_eq M.h M.f M.P).2.1] at K'
  have hw : M.h * t ≤ (v - u) * u := by unfold v u; linarith only [K']
  have posh : 0 < M.h ^ 2 := pow_pos M.h0 2
  have e := mul_le_mul_of_nonneg_right H M.h0.le
  linarith only [hw, sq_nonneg (v - 2 * u), pow_le_pow_left₀ v0 hv 2, posh, e]

theorem y_small (K : PairPlacement M) : M.P.2 < M.h := by
  obtain ⟨-, -, -, -, Pk, -, -, -⟩ := anchor_area_bounds M.h M.f t M.h0 M.h1 M.f0 M.f1
    M.t_pos M.P M.p_mem M.p_floor
  have h := ge_of_abs_ge Pk M.p_cell.2.1.le
  rw [(lineL_lineK_lineN_eq M.h M.f M.P).2.1] at h
  have k := mul_le_mul (show 1 - M.h ≤ (1 / 4 : ℝ) by linarith only [M.require_large_h])
    (M.x_small K).le M.p_mem.1 (by norm_num)
  linarith only [h, k, M.lower]

/-- The weighted area inequality gives the strict D-side comparison in both orientations. -/
theorem side_strict (K : PairPlacement M) {c : ℝ} (hc : c ≤ 6 / 5) :
    (M.h + c) * M.P.1 + (M.P.2 - M.P.1) - M.h < 0 := by
  suffices h : (M.h + (6 / 5 : ℝ)) * M.P.1 + (M.P.2 - M.P.1) - M.h < 0 by
    linarith only [h, mul_le_mul_of_nonneg_right hc M.p_mem.1]
  by_contra! hn
  let A : ℝ := 6 / 5
  let u := M.P.2 - M.P.1 - t
  let B := A * (M.h - t)
  let C := M.h * (M.h + A) * t
  have A0 : 0 < A := by norm_num [A]
  have u0 : 0 < u := by unfold u; linarith only [K.p_depth, M.t_pos]
  have Pk := K.weighted
  rw [(lineL_lineK_lineN_eq M.h M.f M.P).2.1] at Pk
  have mul := mul_le_mul_of_nonneg_right
    (show M.h - (M.P.2 - M.P.1) ≤ (M.h + A) * M.P.1 by unfold A; linarith only [hn])
    (mul_pos M.h0 u0).le
  have mul' := mul_le_mul_of_nonneg_left Pk (show 0 ≤ M.h + A by linarith only [M.h0, A0])
  change (M.h + A) * (M.h * t) ≤ (M.h + A) * ((M.h * (1 - M.P.1) - (M.P.2 - M.P.1)) * u) at mul'
  have quad : A * u ^ 2 - B * u + C ≤ 0 := by unfold B C u at *; linarith only [mul, mul']
  have hT : (3 / 25 : ℝ) * M.h ≤ t := by linarith only [M.h_small, M.lower]
  have B0 : 0 ≤ B := mul_nonneg A0.le (by linarith only [M.depth_lt_h, K.p_depth, M.t_pos])
  have Bcap : B ≤ A * (22 / 25) * M.h := by
    have h := mul_le_mul_of_nonneg_left hT A0.le
    unfold B
    linarith only [h]
  have hs₁ := pow_le_pow_left₀ B0 Bcap 2
  have hs₂ := mul_le_mul_of_nonneg_right hT (mul_nonneg (show 0 ≤ 4 * A ^ 2 by positivity) M.h0.le)
  have t10 : (1 / 10 : ℝ) ≤ t := by linarith only [M.lower]
  have hs₃ := mul_le_mul_of_nonneg_right t10 (mul_nonneg (by positivity : 0 ≤ 4 * A) (sq_nonneg M.h))
  have d : B ^ 2 < 4 * A * C := by
    unfold C A at *
    linarith only [hs₁, hs₂, hs₃, pow_pos M.h0 2]
  have q := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * A by positivity) quad
  linarith only [d, q, sq_nonneg (2 * A * u - B)]

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.MixedPair
