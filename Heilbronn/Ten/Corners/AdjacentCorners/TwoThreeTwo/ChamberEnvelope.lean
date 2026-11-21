module

public import Heilbronn.Common.TwoInteriorPoints

/-!
# Exact rational comparisons for the triangular-left chamber
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Chamber

local notation "σ" => ((93 : ℝ) / 1000)

def u (z : ℝ) : ℝ := 1 - σ / z

def residual (b z d : ℝ) : ℝ := 1 - z - (1 - b) * d

def v (b z d : ℝ) : ℝ := 1 - σ * (2 - b - z) / ((1 - z) * residual b z d)

def estimate (z d A B : ℝ) : ℝ := d * A * B - σ * (A * z / (1 - z) + B * (1 - z) / z)

def cap (b z d : ℝ) : ℝ := estimate z d (u z) (v b z d)

def halfEnvelope (d : ℝ) : ℝ := (d + 6 * σ - 2) * (d ^ 2 + 4 * d * σ - 2 * d + 4 * σ) / (d - 2) ^ 2

def edgeEnvelope (d : ℝ) : ℝ :=
  (d ^ 2 + 2 * d * σ - d + σ) * (d ^ 2 + 4 * d * σ - d + 2 * σ ^ 2 - σ) /
    (d * (d + σ - 1) ^ 2)

def junction : ℝ := 407 / 750

def upper : ℝ := 41160688 / 447993375

theorem upper_lt : upper < σ := by norm_num [upper]

/-- When the estimate is positive, increasing either auxiliary ratio increases it. -/
theorem estimate_mono {z d A B A' B' : ℝ} (hz : 0 < z) (hz₁ : z < 1)
    (hA : 0 < A) (hB : 0 < B) (hAA : A ≤ A') (hBB : B ≤ B')
    (h : σ ≤ estimate z d A B) : estimate z d A B ≤ estimate z d A' B' := by
  let q := 1 - z
  have q0 : 0 < q := sub_pos.mpr hz₁
  have e1 : estimate z d A B = A * (d * B - σ * z / q) - σ * B * q / z := by
    unfold estimate q; ring
  have slope₁ : 0 ≤ d * B - σ * z / q := by
    by_contra! hn
    have hh := mul_neg_of_pos_of_neg hA hn
    have hq := div_nonneg (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ σ) hB.le) q0.le) hz.le
    linarith only [h, e1, hh, hq]
  have g1 : estimate z d A B ≤ estimate z d A' B := by
    have e : estimate z d A' B = A' * (d * B - σ * z / q) - σ * B * q / z := by
      unfold estimate q; ring
    linarith only [e1, e, mul_le_mul_of_nonneg_right hAA slope₁]
  have e2 : estimate z d A' B = B * (d * A' - σ * q / z) - σ * A' * z / q := by
    unfold estimate q; ring
  have slope₂ : 0 ≤ d * A' - σ * q / z := by
    by_contra! hn
    have hh := mul_neg_of_pos_of_neg hB hn
    have hq := div_nonneg (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ σ) (hA.le.trans hAA)) hz.le) q0.le
    linarith only [h, g1, e2, hh, hq]
  have e3 : estimate z d A' B' = B' * (d * A' - σ * q / z) - σ * A' * z / q := by
    unfold estimate q; ring
  linarith only [g1, e2, e3, mul_le_mul_of_nonneg_right hBB slope₂]

theorem v_mono {b b' z d : ℝ} (hb : b ≤ b') (hz : z < 1) (hd : 0 < d)
    (hr : 0 < residual b z d) : v b z d ≤ v b' z d := by
  have hr' : 0 < residual b' z d := by
    unfold residual at *
    linarith only [hr, mul_nonneg (sub_nonneg.mpr hb) hd.le]
  have hq := sub_pos.mpr hz
  have e : v b' z d - v b z d = σ * (b' - b) * (d + 1) / (residual b z d * residual b' z d) := by
    unfold v
    field_simp [hq.ne', hr.ne', hr'.ne']
    unfold residual
    ring
  rw [← sub_nonneg, e]
  positivity

theorem half_le_envelope {z d : ℝ} (hz : 0 < z) (hz₁ : z < 1)
    (hd : 3 * σ ≤ d) (hd' : d ≤ 1 - 4 * σ)
    (hr : 0 < residual (1 / 2) z d) : cap (1 / 2) z d ≤ halfEnvelope d := by
  have hq := sub_pos.mpr hz₁
  have h₂ : d - 2 ≠ 0 := by linarith only [hd']
  have hh : 0 < 2 - d - 2 * z := by unfold residual at hr; linarith only [hr]
  have e : halfEnvelope d - cap (1 / 2) z d =
      σ * (d + 1) * (2 - d - 3 * σ) * (d + 4 * z - 2) ^ 2 /
        (z * (d - 2) ^ 2 * (2 - d - 2 * z)) := by
    unfold cap estimate v u halfEnvelope
    field_simp [hz.ne', hq.ne', hr.ne', h₂, hh.ne']
    unfold residual
    ring
  rw [← sub_nonneg, e]
  exact div_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hd])) (by linarith only [hd']))
    (sq_nonneg _)) (by positivity)

theorem half_envelope_le {d : ℝ} (hd : d ≤ junction) : halfEnvelope d ≤ upper := by
  have h₂ : d - 2 ≠ 0 := by unfold junction at hd; linarith only [hd]
  have e : upper - halfEnvelope d =
      (407 - 750 * d) * (597324500 * d ^ 2 - 1564519037 * d + 994980713) /
        (447993375000 * (d - 2) ^ 2) := by
    unfold upper halfEnvelope
    field_simp [h₂]
    ring
  rw [← sub_nonneg, e]
  unfold junction at hd
  exact div_nonneg (mul_nonneg (by linarith only [hd]) (by linarith only [hd, sq_nonneg d]))
    (by positivity)

private theorem denom_907 {d : ℝ} (h : d ≤ 1 - 4 * σ) : (907 : ℝ) - d * 1000 ≠ 0 := by
  linarith only [h]

private theorem denom_907_neg {d : ℝ} (h : d ≤ 1 - 4 * σ) : (-907 : ℝ) + d * 1000 ≠ 0 := by
  linarith only [h]

private theorem denom_907_sq {d : ℝ} (h : d ≤ 1 - 4 * σ) :
    (822649 : ℝ) - d * 1814000 + d ^ 2 * 1000000 ≠ 0 := by
  rw [show (822649 : ℝ) - d * 1814000 + d ^ 2 * 1000000 = (907 - d * 1000) ^ 2 by ring]
  exact pow_ne_zero _ (denom_907 h)

private theorem edge_residual {z d : ℝ} (hd : d ≠ 0) :
    residual ((z - σ) / d) z d = 1 - σ - d := by
  unfold residual
  field_simp
  ring

/-- Increasing z on the edge b=(z-σ)/d increases the estimate. -/
theorem edge_mono {z w d : ℝ} (hz : 0 < z) (hzw : z ≤ w) (hw : w < 1)
    (hd : 3 * σ ≤ d) (hd' : d ≤ 1 - 4 * σ) :
    cap ((z - σ) / d) z d ≤ cap ((w - σ) / d) w d := by
  have hd₀ : 0 < d := by linarith only [hd]
  have hw₀ := hz.trans_le hzw
  have hz₁ := hzw.trans_lt hw
  have hr : 0 < 1 - σ - d := by linarith only [hd']
  have hr' : d + σ - 1 < 0 := by linarith only [hr]
  have hquad : d ^ 2 + (3 * σ - 1) * d + σ ^ 2 ≤ 0 := by
    have hh := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hd')
    linarith only [hh, hd']
  have e : cap ((w - σ) / d) w d - cap ((z - σ) / d) z d =
      σ * (d + 1) * (w - z) * (d ^ 2 + (3 * σ - 1) * d + σ ^ 2) /
        (d * w * z * (d + σ - 1)) := by
    unfold cap estimate v u
    rw [edge_residual hd₀.ne', edge_residual hd₀.ne']
    field_simp [hd₀.ne', hw₀.ne', hz.ne', (sub_pos.mpr hw).ne', (sub_pos.mpr hz₁).ne', hr.ne', hr'.ne]
    ring_nf
    field_simp [denom_907 hd', denom_907_neg hd']
    ring
  rw [← sub_nonneg, e]
  refine div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ?_ hquad) ?_
  · exact mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hd])) (sub_nonneg.mpr hzw)
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hr'.le

theorem edge_value {d : ℝ} (hd : 3 * σ ≤ d) (hd' : d ≤ 1 - 4 * σ) :
    cap (((1 - σ - d) - σ) / d) (1 - σ - d) d = edgeEnvelope d := by
  have hd₀ : 0 < d := by linarith only [hd]
  have hs : 0 < σ + d := by linarith only [hd]
  have hr : 0 < 1 - σ - d := by linarith only [hd']
  have hr' : d + σ - 1 < 0 := by linarith only [hr]
  unfold cap estimate v u edgeEnvelope
  rw [edge_residual hd₀.ne']
  have he : 1 - (1 - σ - d) = σ + d := by ring
  rw [he]
  field_simp [hd₀.ne', hr.ne', hr'.ne, hs.ne']
  ring_nf
  field_simp [denom_907 hd', denom_907_sq hd']
  ring

theorem edge_envelope_le {d : ℝ} (hd : junction ≤ d) (hd' : d ≤ 1 - 4 * σ) :
    edgeEnvelope d ≤ upper := by
  let w := d - junction
  have hw : 0 ≤ w := sub_nonneg.mpr hd
  have hw' : w ≤ 9 / 100 := by unfold junction at *; dsimp [w, junction]; linarith only [hd']
  have hd₀ : 0 < d := by unfold junction at hd; linarith only [hd]
  have hr : d + σ - 1 < 0 := by linarith only [hd']
  have e : upper - edgeEnvelope d =
      w * (-w ^ 3 - (76073907 / 119464900 : ℝ) * w ^ 2 +
        (62851759133 / 1791973500000 : ℝ) * w + 249203883913 / 7377750000000) /
        (d * (d + σ - 1) ^ 2) := by
    unfold upper edgeEnvelope w junction
    field_simp [hd₀.ne', hr.ne]
    ring_nf
    field_simp [denom_907_sq hd']
    ring
  rw [← sub_nonneg, e]
  refine div_nonneg (mul_nonneg hw ?_) (by positivity)
  linarith only [pow_le_pow_left₀ hw hw' 3, pow_le_pow_left₀ hw hw' 2, hw]

/-- Both clipped upper choices of b give the same rational cap. -/
theorem cap_bound {b z d : ℝ} (hb : b ≤ 1 / 2) (hz : 0 < z) (hz₁ : z < 1)
    (hd : 3 * σ ≤ d) (hd' : d ≤ 1 - 4 * σ)
    (hD : σ ≤ z - b * d) (hE : d ≤ 1 - z - σ) (hr : 0 < residual b z d)
    (hu : 0 < u z) (hB : 0 < v b z d) (h : σ ≤ cap b z d) : cap b z d ≤ upper := by
  have hd₀ : 0 < d := by linarith only [hd]
  have hb' : b ≤ (z - σ) / d := (le_div_iff₀ hd₀).mpr (by linarith only [hD])
  have compare (b' : ℝ) (hle : b ≤ b') : cap b z d ≤ cap b' z d := by
    exact estimate_mono hz hz₁ hu hB le_rfl (v_mono hle hz₁ hd₀ hr) h
  by_cases hhalf : (1 / 2 : ℝ) ≤ (z - σ) / d
  · have hs := (le_div_iff₀ hd₀).mp hhalf
    have hJ : d ≤ junction := by unfold junction; linarith only [hs, hE]
    have hr' : 0 < residual (1 / 2) z d := by
      unfold residual at *
      linarith only [hr, mul_nonneg (sub_nonneg.mpr hb) hd₀.le]
    exact (compare _ hb).trans ((half_le_envelope hz hz₁ hd hd' hr').trans (half_envelope_le hJ))
  · have hsmall := (div_le_iff₀ hd₀).mp (le_of_not_ge hhalf)
    have h' := compare _ hb'
    by_cases hJ : d ≤ junction
    · let w := σ + d / 2
      have hz_w : z ≤ w := by unfold w; linarith only [hsmall]
      have hw : w < 1 := by unfold w; linarith only [hd']
      have hw₀ := hz.trans_le hz_w
      have hbw : (w - σ) / d = 1 / 2 := by unfold w; field_simp; ring
      have hr' : 0 < residual (1 / 2) w d := by unfold w residual; linarith only [hd']
      exact h'.trans ((edge_mono hz hz_w hw hd hd').trans (hbw ▸
        (half_le_envelope hw₀ hw hd hd' hr').trans (half_envelope_le hJ)))
    · have hz_w : z ≤ 1 - σ - d := by linarith only [hE]
      have hw : 1 - σ - d < 1 := by linarith only [hd]
      exact h'.trans ((edge_mono hz hz_w hw hd hd').trans
        ((edge_value hd hd').le.trans (edge_envelope_le (le_of_not_ge hJ) hd')))

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Chamber
