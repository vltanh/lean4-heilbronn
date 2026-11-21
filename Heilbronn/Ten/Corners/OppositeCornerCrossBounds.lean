module

public import Heilbronn.Ten.Corners.OppositeCornerCrossSigns

/-!
# Incompatible wedge clearances for a central cross pair

Section 8 of `n10/hand/OPPOSITE_CORNERS.md`. Clearing the positive
denominators gives two factorizations that locate the maximum at the
intersection of the two upper bounds on the right contact.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

private abbrev σ : ℝ := 93 / 1000
private abbrev c : ℝ := 89 / 100
private abbrev r : ℝ := 11 / 100
private abbrev F₀ : ℝ := 307 / 1000
private abbrev k : ℝ := 1521 / 2500
private abbrev h₀ : ℝ := 338 / 385
private abbrev peak : ℝ := 4890476239 / 17532270000

private def wedgeCoordinate (h : ℝ) : ℝ := (c * h - (c + 3) * σ) / (h + c * r)
private def wedgeArea (h f : ℝ) : ℝ := f * (h - σ) + (1 - h - f * r) * wedgeCoordinate h

private theorem wedgeCoordinate_lt {h : ℝ} (hh : 0 < h) : wedgeCoordinate h < c := by
  unfold wedgeCoordinate
  rw [div_lt_iff₀ (by positivity : 0 < h + c * r)]
  dsimp [c, r, σ]
  linarith

private theorem wedgeArea_mono {h f f' : ℝ} (hh : 2 / 3 < h) (hf : f ≤ f') :
    wedgeArea h f ≤ wedgeArea h f' := by
  have hU := wedgeCoordinate_lt (by linarith only [hh] : 0 < h)
  have hC : 0 ≤ h - σ - r * wedgeCoordinate h := by
    have hR := mul_le_mul_of_nonneg_left hU.le (show 0 ≤ r by norm_num)
    dsimp [σ, c, r] at *
    linarith only [hh, hR]
  unfold wedgeArea
  nlinarith only [mul_nonneg (sub_nonneg.mpr hf) hC]

private theorem wedgeArea_le_peak {h f : ℝ} (hh : 2 / 3 < h)
    (hf : f ≤ F₀) (hprod : k ≤ h * (1 - f)) : wedgeArea h f ≤ peak := by
  have hhpos : 0 < h := by linarith only [hh]
  have hhden : 0 < h + c * r := by positivity
  rcases le_total h h₀ with hh₀ | hh₀
  · have hf' : f ≤ 1 - k / h := by
      have hd : k / h ≤ 1 - f := (div_le_iff₀ hhpos).mpr (by linarith only [hprod])
      linarith only [hd]
    apply (wedgeArea_mono hh hf').trans
    have he : (peak - wedgeArea h (1 - k / h)) * (h * (h + c * r)) =
        (338 - 385 * h) * (250461000000 * h ^ 2 + 837905917000 * h + 48425882967)
          / 876613500000000 := by
      dsimp [peak, wedgeArea, wedgeCoordinate, k, c, r, σ]
      field_simp
      ring
    have hfac : 0 ≤ 338 - 385 * h := by dsimp [h₀] at hh₀; linarith only [hh₀]
    have hpos : 0 ≤ (338 - 385 * h) *
        (250461000000 * h ^ 2 + 837905917000 * h + 48425882967) / 876613500000000 :=
      div_nonneg (mul_nonneg hfac (by positivity)) (by norm_num)
    rw [← he] at hpos
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right (mul_pos hhpos hhden)).mp hpos)
  · apply (wedgeArea_mono hh hf).trans
    have he : (peak - wedgeArea h F₀) * (h + c * r) =
        (385 * h - 338) * (13274433000 * h - 9846510169) / 8766135000000 := by
      dsimp [peak, wedgeArea, wedgeCoordinate, F₀, c, r, σ]
      field_simp
      ring
    have hfac₁ : 0 ≤ 385 * h - 338 := by dsimp [h₀] at hh₀; linarith only [hh₀]
    have hfac₂ : 0 ≤ 13274433000 * h - 9846510169 := by dsimp [h₀] at hh₀; linarith only [hh₀]
    have hpos := div_nonneg (mul_nonneg hfac₁ hfac₂) (by norm_num : 0 ≤ (8766135000000 : ℝ))
    rw [← he] at hpos
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right hhden).mp hpos)

/-- The two wedge bounds obtained from subdivision at the upper point are
incompatible with the central separation and side-contact bounds. -/
theorem cross_wedge_false {h b f d u v : ℝ}
    (hh : 2 / 3 < h) (hh₁ : h ≤ 89 / 100) (hb : 0 < b) (hb₁ : b ≤ 89 / 100)
    (hf : 0 ≤ f) (hf₁ : f ≤ 307 / 1000) (hd : 11 / 100 ≤ d)
    (hprod : 1521 / 2500 ≤ h * (1 - f)) (hu : 0 ≤ u) (hv : 93 / 1000 + d * u ≤ v)
    (hHB : 3 * (93 / 1000) ≤ h * b - h * u - b * v)
    (hHF : 3 * (93 / 1000) ≤ f * h - f * v + (1 - h) * u) : False := by
  change h ≤ c at hh₁
  change b ≤ c at hb₁
  change f ≤ F₀ at hf₁
  change r ≤ d at hd
  change σ + d * u ≤ v at hv
  change 3 * σ ≤ h * b - h * u - b * v at hHB
  change 3 * σ ≤ f * h - f * v + (1 - h) * u at hHF
  have hhpos : 0 < h := by linarith only [hh]
  have hu₀ : σ + r * u ≤ v := by
    have hr := mul_le_mul_of_nonneg_right hd hu
    linarith only [hv, hr]
  have hB : (h + b * r) * u ≤ h * b - (b + 3) * σ := by
    nlinarith only [hHB, mul_le_mul_of_nonneg_left hu₀ hb.le]
  have hU : u ≤ wedgeCoordinate h := by
    unfold wedgeCoordinate
    rw [le_div_iff₀ (by positivity : 0 < h + c * r)]
    have hc₀ : 0 ≤ c - b := sub_nonneg.mpr hb₁
    have hdet : (h + b * r) * (c * h - (c + 3) * σ) -
        (h + c * r) * (h * b - (b + 3) * σ) =
        (c - b) * (h * (h - σ) + 3 * r * σ) := by ring
    have hcoeff : 0 ≤ h * (h - σ) + 3 * r * σ := by
      have hs : 0 ≤ h - σ := by dsimp [σ]; linarith only [hh]
      positivity
    have hprod := mul_nonneg hc₀ hcoeff
    have hcalc := mul_le_mul_of_nonneg_right hB (show 0 ≤ h + c * r by positivity)
    have hchain : (u * (h + c * r)) * (h + b * r) ≤
        (c * h - (c + 3) * σ) * (h + b * r) := by
      nlinarith only [hdet, hprod, hcalc]
    exact le_of_mul_le_mul_right hchain (show 0 < h + b * r by positivity)
  have hcoef : 0 ≤ 1 - h - f * r := by
    have h := mul_le_mul_of_nonneg_right hf₁ (show 0 ≤ r by norm_num)
    dsimp [c, r, F₀] at *
    linarith only [hh₁, h]
  have hbound : 3 * σ ≤ wedgeArea h f := by
    unfold wedgeArea
    nlinarith only [hHF, mul_le_mul_of_nonneg_left hu₀ hf, mul_le_mul_of_nonneg_left hU hcoef]
  have ht := hbound.trans (wedgeArea_le_peak hh hf₁ hprod)
  norm_num [peak, σ] at ht

end Heilbronn.Ten.OppositeCorners
