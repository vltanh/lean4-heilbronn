module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.ChamberEnvelope

/-!
# The seven clearance inequalities of the forbidden chamber
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Chamber

local notation "σ" => ((93 : ℝ) / 1000)

/-- The chamber clearances imply the positive rational estimate ruled out by the envelope. -/
theorem clearances_contradict {b p z x j d h : ℝ} (hb : b ≤ 1 / 2)
    (hp : σ ≤ p) (hpz : p < z) (hzx : z < x) (hx : x < 1)
    (hd : 3 * σ ≤ d) (hd' : d ≤ 1 - 4 * σ)
    (dPZ : σ ≤ z * j - p * d)
    (cXZ : σ ≤ (1 - z) * h - (1 - x) * d)
    (bCX : σ ≤ (1 - x) - (1 - b) * h)
    (dBZ : σ ≤ z - b * d)
    (eCZ : d ≤ 1 - z - σ)
    (pXZ : σ ≤ d * (x - p) + j * (z - x) + h * (p - z)) : False := by
  let A := (z - p) / z
  let B := (x - z) / (1 - z)
  have hz : 0 < z := by linarith only [hp, hpz]
  have hz₁ := hzx.trans hx
  have hq : 0 < 1 - z := sub_pos.mpr hz₁
  have hA : 0 < A := div_pos (sub_pos.mpr hpz) hz
  have hB : 0 < B := div_pos (sub_pos.mpr hzx) hq
  have j' : (σ + p * d) / z ≤ j := by
    rw [div_le_iff₀ hz]
    linarith only [dPZ]
  have h' : (σ + (1 - x) * d) / (1 - z) ≤ h := by
    rw [div_le_iff₀ hq]
    linarith only [cXZ]
  have hu₁ := mul_le_mul_of_nonpos_right j' (sub_nonpos.mpr hzx.le)
  have hu₂ := mul_le_mul_of_nonpos_right h' (sub_nonpos.mpr hpz.le)
  have e : estimate z d A B = d * (x - p) + (σ + p * d) / z * (z - x) +
      (σ + (1 - x) * d) / (1 - z) * (p - z) := by
    unfold estimate A B
    field_simp [hz.ne', hq.ne']
    ring
  have hEst : σ ≤ estimate z d A B := by linarith only [pXZ, hu₁, hu₂, e]
  have ha : A ≤ u z := by
    unfold A u
    rw [← div_self hz.ne', ← sub_div, div_le_div_iff_of_pos_right hz]
    linarith only [hp]
  have h₁ := mul_le_mul_of_nonneg_right cXZ (show 0 ≤ 1 - b by linarith only [hb])
  have h₂ := mul_le_mul_of_nonneg_left bCX hq.le
  have hprod : σ * (2 - b - z) ≤ (1 - x) * residual b z d := by
    unfold residual
    linarith only [h₁, h₂]
  have hr : 0 < residual b z d := by
    by_contra! hn
    have hp := mul_pos (by norm_num : 0 < σ) (show 0 < 2 - b - z by linarith only [hb, hz₁])
    linarith only [hprod, hp, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.le) hn]
  have hq' : 0 < (1 - z) * residual b z d := mul_pos hq hr
  have he : 1 - B = (1 - x) / (1 - z) := by unfold B; field_simp; ring
  have hbe : B ≤ v b z d := by
    unfold v
    rw [le_sub_comm, he, div_le_div_iff₀ hq' hq]
    have hh := mul_le_mul_of_nonneg_right hprod hq.le
    linarith only [hh]
  have hCap : σ ≤ cap b z d := hEst.trans (estimate_mono hz hz₁ hA hB ha hbe hEst)
  have hU := cap_bound hb hz hz₁ hd hd' dBZ eCZ hr (hA.trans_le ha) (hB.trans_le hbe) hCap
  exact (not_lt_of_ge (hCap.trans hU)) upper_lt

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Chamber
