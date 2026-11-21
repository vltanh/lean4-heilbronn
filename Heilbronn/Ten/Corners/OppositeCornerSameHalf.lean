module

public import Heilbronn.Ten.Corners.OppositeCornerSeparation

/-!
# Same-half pairs in an opposite-corner triangle

The determinant and clearance argument in `n10/hand/C2_SAME_HALF_CORNER.md`.
The quadratic maximum is bounded directly using the contact bounds.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

private abbrev σ : ℝ := 93 / 1000
private abbrev c : ℝ := 89 / 100
private abbrev r : ℝ := 11 / 100
private abbrev D : ℝ := 93 / 445
private abbrev Q₀ : ℝ := 61633 / 178000

/-- An interior corner triangle clearance gives an upper bound on the
sum of the two coordinates when both contacts are at most `89/100`. -/
theorem corner_sum_le {h b p u : ℝ} (hh : 0 < h) (hb : 0 < b) (hhc : h ≤ 89 / 100)
    (hbc : b ≤ 89 / 100) (hp : 0 ≤ p) (hu : 0 ≤ u)
    (hclear : h * p + b * u ≤ h * b - 93 / 1000) :
    p + u ≤ 6991 / 8900 := by
  change h ≤ c at hhc
  change b ≤ c at hbc
  change h * p + b * u ≤ h * b - σ at hclear
  have hprod : h * b ≤ c^2 := by
    simpa [pow_two] using mul_le_mul hhc hbc hb.le (show 0 ≤ c by norm_num)
  have hw : (h * b) * (p + u) ≤ c * (h * b - σ) := by
    have hp' := mul_le_mul_of_nonneg_right hbc (mul_nonneg hh.le hp)
    have hu' := mul_le_mul_of_nonneg_right hhc (mul_nonneg hb.le hu)
    nlinarith only [hp', hu', mul_le_mul_of_nonneg_left hclear (by norm_num : 0 ≤ c)]
  apply le_of_mul_le_mul_left _ (mul_pos hh hb)
  dsimp [c, σ] at hprod hw
  nlinarith only [hprod, hw]

private theorem corner_quadratic_lt {h b q : ℝ} (hh : 0 < h) (hb : 0 < b)
    (hhc : h ≤ c) (hbc : b ≤ c) (hpos : 0 < h - σ - σ / b) :
    q * ((h - σ - σ / b) - (1 + h / b) * q) < σ := by
  let L := h - σ - σ / b
  let K := 1 + h / b
  let Lc := c - σ - σ / c
  have hK : 0 < K := by dsimp [K]; positivity
  have hc : 0 < c := by norm_num
  have hσdiv := div_le_div_of_nonneg_left (show 0 ≤ σ by norm_num) hb hbc
  have hL : L ≤ Lc := sub_le_sub (sub_le_sub_right hhc σ) hσdiv
  have hLc : 0 < Lc := by norm_num [Lc, c, σ]
  have hfac : 0 ≤ 2 - Lc / c := by norm_num [Lc, c, σ]
  have hLscale : 2 * L ≤ K * Lc := by
    have he : (1 + h / c) * Lc - 2 * (h - σ - σ / c) =
        (c - h) * (2 - Lc / c) := by
      dsimp [Lc, c, σ]
      ring
    have hm := div_le_div_of_nonneg_left hh.le hb hbc
    have hm' := mul_le_mul_of_nonneg_right (add_le_add_left hm 1) hLc.le
    have hdiff := mul_nonneg (sub_nonneg.mpr hhc) hfac
    dsimp [L, K] at *
    linarith only [he, hσdiv, hm', hdiff]
  have hLsq : 2 * L^2 ≤ K * Lc^2 := by
    have hL₀ : 0 ≤ L := hpos.le
    have h₁ := mul_le_mul_of_nonneg_right hLscale hL₀
    have h₂ := mul_le_mul_of_nonneg_left hL (mul_nonneg hK.le hLc.le)
    nlinarith only [h₁, h₂]
  have hC : Lc^2 < 8 * σ := by norm_num [Lc, c, σ]
  have hS := sq_nonneg (L - 2 * K * q)
  have hQ : 4 * K * (q * (L - K * q)) < 4 * K * σ := by
    nlinarith only [hS, hLsq, mul_lt_mul_of_pos_left hC hK]
  exact lt_of_mul_lt_mul_left hQ (show 0 ≤ 4 * K by positivity)

private theorem corner_determinant_signs {h b p u q v : ℝ}
    (hh : 0 < h) (hb : 0 < b) (hhc : h ≤ c) (hbc : b ≤ c)
    (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q)
    (hu : p + σ ≤ u) (hv : q + σ ≤ v)
    (hpH : h * p + b * u ≤ h * b - σ) (hqH : h * q + b * v ≤ h * b - σ)
    (hA : σ ≤ |p * v - u * q|) (hH : σ ≤ |p * v - u * q + h * (q - p)|) :
    p * v - u * q ≤ -σ ∧ σ ≤ p * v - u * q + h * (q - p) := by
  let L := h - σ - σ / b
  let K := 1 + h / b
  have hK : 0 < K := by dsimp [K]; positivity
  have hpu : u ≤ h - σ / b - (h / b) * p := by
    have he : (h - σ / b - (h / b) * p) * b = h * b - σ - h * p := by field_simp
    exact le_of_mul_le_mul_right (by rw [he]; linarith only [hpH]) hb
  have hqv : v ≤ h - σ / b - (h / b) * q := by
    have he : (h - σ / b - (h / b) * q) * b = h * b - σ - h * q := by field_simp
    exact le_of_mul_le_mul_right (by rw [he]; linarith only [hqH]) hb
  have hKq := mul_pos hK hq
  have hL : 0 < L := by
    dsimp [L, K, σ] at *
    nlinarith only [hv, hqv, hKq]
  have hbound : q * (L - K * q) < σ := corner_quadratic_lt hh hb hhc hbc hL
  have hCA : 0 ≤ h - σ / b - K * q := by
    dsimp [K, σ] at *
    nlinarith only [hv, hqv]
  have hCH : 0 ≤ h - σ - K * q := by
    have hs := div_pos (show 0 < σ by norm_num) hb
    dsimp [K, σ] at *
    nlinarith only [hv, hqv, hs]
  have hLA : p * v - u * q ≤ q * (L - K * q) := by
    have hx := mul_le_mul_of_nonneg_left hqv hp
    have hy := mul_le_mul_of_nonneg_right hu hq.le
    have hz := mul_le_mul_of_nonneg_right hpq hCA
    dsimp [L, K, σ] at *
    nlinarith only [hx, hy, hz]
  have hLH : -(p * v - u * q + h * (q - p)) ≤ q * (L - K * q) := by
    have hx := mul_le_mul_of_nonneg_left hv hp
    have hy := mul_le_mul_of_nonneg_right hpu hq.le
    have hz := mul_le_mul_of_nonneg_right hpq hCH
    dsimp [L, K, σ] at *
    nlinarith only [hx, hy, hz]
  have ha : σ ≤ -(p * v - u * q) := by
    rcases le_abs'.1 hA with ha | ha
    · linarith only [ha]
    · linarith only [ha, hLA, hbound]
  have hh' : σ ≤ p * v - u * q + h * (q - p) := by
    rcases le_abs'.1 hH with h | h
    · linarith only [h, hLH, hbound]
    · exact h
  exact ⟨by linarith only [ha], hh'⟩

private theorem same_half_AHB_ordered {h b f p u q v : ℝ}
    (hh : 0 < h) (hb : 0 < b) (hhc : h ≤ c) (hbc : b ≤ c) (hf : r ≤ f)
    (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q)
    (hu : p + σ ≤ u) (hv : q + σ ≤ v)
    (hpH : h * p + b * u ≤ h * b - σ) (hqH : h * q + b * v ≤ h * b - σ)
    (hpF : σ ≤ p - f * u)
    (hA : σ ≤ |p * v - u * q|) (hH : σ ≤ |p * v - u * q + h * (q - p)|) : False := by
  obtain ⟨ha, hH⟩ := corner_determinant_signs hh hb hhc hbc hp hq hpq hu hv hpH hqH hA hH
  have hgap : D ≤ q - p := by
    have hg : 2 * σ ≤ h * (q - p) := by linarith only [ha, hH]
    have hd := mul_le_mul_of_nonneg_right hhc (sub_nonneg.mpr hpq)
    dsimp [c, D, σ] at *
    linarith only [hg, hd]
  have hqu : q ≤ Q₀ := by
    have h := corner_sum_le hh hb hhc hbc hq.le (by linarith only [hv, hq, show 0 < σ by norm_num]) hqH
    dsimp [Q₀, σ] at *
    linarith only [h, hv]
  have hru : u ≤ (p - σ) / r := by
    rw [le_div_iff₀ (show 0 < r by norm_num)]
    have h := mul_le_mul_of_nonneg_right hf ((show 0 ≤ u by linarith only [hu, hp, show 0 < σ by norm_num]))
    linarith only [h, hpF]
  have hdq : D ≤ q := by linarith only [hgap, hp]
  have hcoeff : 0 ≤ q * (1 / r - 1) - σ := by
    dsimp [r, σ, D] at *
    linarith only [hdq]
  have hb₁ := mul_le_mul_of_nonneg_left hru hq.le
  have hb₂ := mul_le_mul_of_nonneg_left hv hp
  have hb₃ := mul_le_mul_of_nonneg_right (show p ≤ q - D by linarith only [hgap]) hcoeff
  have hquad : σ ≤ q * (q - D) * (1 / r - 1) - σ * q / r - σ * (q - D) := by
    dsimp [σ, D, r] at *
    nlinarith only [ha, hb₁, hb₂, hb₃]
  have hpq := mul_nonneg (sub_nonneg.mpr hdq) (sub_nonneg.mpr hqu)
  dsimp [σ, D, r, Q₀] at *
  nlinarith only [hquad, hpq, hqu]

/-- Two upper central points cannot share the corner triangle `AHB`.
The assumptions are exactly the clearances of `AEP`, `AEQ`, `HBP`,
`HBQ`, `AFP`, `AFQ`, `APQ`, and `HPQ`. -/
theorem same_half_AHB_false {h b f p u q v : ℝ}
    (hh : 0 < h) (hb : 0 < b) (hhc : h ≤ 89 / 100) (hbc : b ≤ 89 / 100)
    (hf : 11 / 100 ≤ f) (hp : 0 < p) (hq : 0 < q)
    (hu : p + 93 / 1000 ≤ u) (hv : q + 93 / 1000 ≤ v)
    (hpH : h * p + b * u ≤ h * b - 93 / 1000) (hqH : h * q + b * v ≤ h * b - 93 / 1000)
    (hpF : 93 / 1000 ≤ p - f * u) (hqF : 93 / 1000 ≤ q - f * v)
    (hA : 93 / 1000 ≤ |p * v - u * q|) (hH : 93 / 1000 ≤ |p * v - u * q + h * (q - p)|) : False := by
  rcases le_total p q with hpq | hqp
  · exact same_half_AHB_ordered hh hb hhc hbc hf hp.le hq hpq hu hv hpH hqH hpF hA hH
  · apply same_half_AHB_ordered hh hb hhc hbc hf hq.le hp hqp hv hu hqH hpH hqF
    · rw [show q * u - v * p = -(p * v - u * q) by ring, abs_neg]
      exact hA
    · rw [show q * u - v * p + h * (p - q) = -(p * v - u * q + h * (q - p)) by ring, abs_neg]
      exact hH

end Heilbronn.Ten.OppositeCorners
