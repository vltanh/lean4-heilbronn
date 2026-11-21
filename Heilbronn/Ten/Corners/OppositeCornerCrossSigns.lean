module

public import Heilbronn.Ten.Corners.OppositeCornerSameHalf

/-!
# Signs of the pair line for a central cross pair

Section 7 of `n10/hand/OPPOSITE_CORNERS.md`. In coordinates
`(y, x - f*y)`, the point constraints bound both points between two
affine functions of their second coordinate.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

private abbrev σ : ℝ := 93 / 1000
private abbrev c : ℝ := 89 / 100
private abbrev r : ℝ := 11 / 100
private abbrev L : ℝ := 6991 / 8900

private theorem affine_corridor_bound {s a b c₁ c₂ x y u v : ℝ}
    (hs : 0 < s) (ha : 0 ≤ a) (hb : b ≤ 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hy : 0 < y) (hv : 0 < v)
    (hx₁ : a + c₁ * y ≤ x) (hu₂ : u ≤ b - c₂ * v)
    (hA : s ≤ -(x * v - y * u)) (hF : s ≤ -((x - 1) * v - y * (u - 1))) :
    0 < b - a ∧ 4 * s * (c₁ + c₂) ≤ (b - a)^2 := by
  have hc : 0 ≤ c₁ + c₂ := add_nonneg hc₁ hc₂
  have hm : 0 < min y v := lt_min hy hv
  have hq : s ≤ (b - a) * min y v - (c₁ + c₂) * (min y v)^2 := by
    rcases le_total y v with hyv | hvy
    · rw [min_eq_left hyv]
      have h₁ := mul_le_mul_of_nonneg_right hx₁ hv.le
      have h₂ := mul_le_mul_of_nonneg_left hu₂ hy.le
      have h₃ := mul_le_mul_of_nonneg_right hyv (add_nonneg ha (mul_nonneg hc hy.le))
      nlinarith only [hA, h₁, h₂, h₃]
    · rw [min_eq_right hvy]
      have h₁ := mul_le_mul_of_nonneg_right hx₁ hv.le
      have h₂ := mul_le_mul_of_nonneg_left hu₂ hy.le
      have h₃ := mul_le_mul_of_nonneg_right hvy (add_nonneg (sub_nonneg.mpr hb) (mul_nonneg hc hv.le))
      nlinarith only [hF, h₁, h₂, h₃]
  constructor
  · by_contra! hn
    nlinarith only [hq, hs, mul_nonpos_of_nonpos_of_nonneg hn hm.le, mul_nonneg hc (sq_nonneg (min y v))]
  · nlinarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ 4 * (c₁ + c₂) by positivity),
      sq_nonneg (b - a - 2 * (c₁ + c₂) * min y v)]

private def corridorDenominator (f d : ℝ) : ℝ := (1 + d) * (1 + f) * (1 - f * d)
private def corridorNumerator (f d : ℝ) : ℝ := L * (1 - f * d) - σ * (1 + f)

private theorem denominator_mono_left {f₀ f d : ℝ} (hf₀ : 0 ≤ f₀) (hff : f₀ ≤ f)
    (hf : f ≤ 31 / 100) (hd₀ : 0 ≤ d) (hd : d ≤ 31 / 100) :
    corridorDenominator f₀ d ≤ corridorDenominator f d := by
  have hf₁ : 0 ≤ f + f₀ := add_nonneg (hf₀.trans hff) hf₀
  have hfd : d * (f + f₀) ≤ (31 / 100) * (62 / 100) :=
    mul_le_mul hd (by linarith only [hff, hf]) hf₁ (by norm_num)
  have hc : 0 ≤ 1 - d - d * (f + f₀) := by linarith only [hd, hfd]
  have he : corridorDenominator f d - corridorDenominator f₀ d =
      (f - f₀) * (1 + d) * (1 - d - d * (f + f₀)) := by unfold corridorDenominator; ring
  have hw := mul_nonneg (mul_nonneg (sub_nonneg.mpr hff) (show 0 ≤ 1 + d by positivity)) hc
  linarith only [he, hw]

private theorem discriminant_impossible {f d : ℝ}
    (hf₀ : r ≤ f) (hf : f ≤ 31 / 100) (hd₀ : r ≤ d) (hd : d ≤ 31 / 100)
    (hN : 0 < corridorNumerator f d)
    (hDisc : 4 * σ * corridorDenominator f d ≤ (corridorNumerator f d)^2) : False := by
  have hrs : 0 ≤ r := by norm_num
  have hrs₁ : r ≤ 31 / 100 := by norm_num
  have hD₁ := denominator_mono_left hrs hf₀ hf (hrs.trans hd₀) hd
  have hD₂ := denominator_mono_left hrs hd₀ hd hrs hrs₁
  have hSym (x y : ℝ) : corridorDenominator x y = corridorDenominator y x := by
    unfold corridorDenominator
    ring
  rw [hSym d r] at hD₂
  have hD := mul_le_mul_of_nonneg_left (hD₂.trans hD₁) (show 0 ≤ 4 * σ by norm_num)
  have hNle : corridorNumerator f d ≤ corridorNumerator r r := by
    have hprod := mul_le_mul hf₀ hd₀ hrs (hrs.trans hf₀)
    unfold corridorNumerator
    dsimp [L, σ, r] at *
    nlinarith only [hprod, hf₀]
  have hNsq := pow_le_pow_left₀ hN.le hNle 2
  have h := hD.trans (hDisc.trans hNsq)
  norm_num [corridorNumerator, corridorDenominator, r, σ, L] at h

/-- With both points in the small opposite-corner triangle and satisfying
the two central clearances, their determinants with `A` and `F` cannot
both be negative by at least the threshold. -/
theorem cross_same_negative_false {f d : ℝ} {P Q : Point}
    (hf₀ : 11 / 100 ≤ f) (hf : f ≤ 31 / 100) (hd₀ : 11 / 100 ≤ d) (hd : d ≤ 31 / 100)
    (hP : P.1 + P.2 ≤ 6991 / 8900) (hQ : Q.1 + Q.2 ≤ 6991 / 8900)
    (hPA : 93 / 1000 ≤ P.1 - f * P.2) (hQA : 93 / 1000 ≤ Q.1 - f * Q.2)
    (hPD : 93 / 1000 ≤ P.2 - d * P.1) (hQD : 93 / 1000 ≤ Q.2 - d * Q.1)
    (hA : 93 / 1000 ≤ -sarea (0, 0) P Q) (hF : 93 / 1000 ≤ -sarea (f, 1) P Q) : False := by
  have hfpos : 0 ≤ f := (by norm_num : 0 ≤ r).trans hf₀
  have hdpos : 0 ≤ d := (by norm_num : 0 ≤ r).trans hd₀
  have hfd : 0 < 1 - f * d := by
    have hb := mul_le_mul hf hd hdpos (by norm_num : (0 : ℝ) ≤ 31 / 100)
    nlinarith only [hb]
  have hf₁ : 0 < 1 + f := by positivity
  let a := σ / (1 - f * d)
  let b := L / (1 + f)
  let c₁ := d / (1 - f * d)
  let c₂ := 1 / (1 + f)
  have hb₁ : b ≤ 1 := by
    dsimp [b]
    rw [div_le_iff₀ hf₁]
    dsimp [L]
    linarith only [hfpos]
  have clearance (X : Point) (hXS : X.1 + X.2 ≤ L) (hXD : σ ≤ X.2 - d * X.1) :
      a + c₁ * (X.1 - f * X.2) ≤ X.2 ∧ X.2 ≤ b - c₂ * (X.1 - f * X.2) := by
    constructor
    · dsimp [a, c₁]
      have he : σ / (1 - f * d) + d / (1 - f * d) * (X.1 - f * X.2) =
          (σ + d * (X.1 - f * X.2)) / (1 - f * d) := by
        field_simp
      rw [he, div_le_iff₀ hfd]
      nlinarith only [hXD]
    · dsimp [b, c₂]
      have he : L / (1 + f) - 1 / (1 + f) * (X.1 - f * X.2) =
          (L - (X.1 - f * X.2)) / (1 + f) := by
        field_simp
      rw [he, le_div_iff₀ hf₁]
      nlinarith only [hXS]
  obtain ⟨_, hP₂⟩ := clearance P hP hPD
  obtain ⟨hQ₁, _⟩ := clearance Q hQ hQD
  have hA' : σ ≤ -(Q.2 * (P.1 - f * P.2) - (Q.1 - f * Q.2) * P.2) := by
    convert hA using 1
    unfold sarea
    ring
  have hF' : σ ≤ -((Q.2 - 1) * (P.1 - f * P.2) - (Q.1 - f * Q.2) * (P.2 - 1)) := by
    convert hF using 1
    unfold sarea
    ring
  have hs : 0 < σ := by norm_num
  obtain ⟨hN, hDisc⟩ := affine_corridor_bound hs (show 0 ≤ a by dsimp [a]; positivity) hb₁
    (show 0 ≤ c₁ by dsimp [c₁]; positivity) (show 0 ≤ c₂ by dsimp [c₂]; positivity)
    (hs.trans_le hQA) (hs.trans_le hPA) hQ₁ hP₂ hA' hF'
  let den := (1 + f) * (1 - f * d)
  have hden : 0 < den := mul_pos hf₁ hfd
  have eN : den * (b - a) = corridorNumerator f d := by
    dsimp [den, a, b, corridorNumerator]
    field_simp
  have eD : den^2 * (c₁ + c₂) = corridorDenominator f d := by
    dsimp [den, c₁, c₂, corridorDenominator]
    field_simp
    ring
  have hD := mul_le_mul_of_nonneg_left hDisc (sq_nonneg den)
  apply discriminant_impossible hf₀ hf hd₀ hd
  · rw [← eN]
    positivity
  · rw [← eD, ← eN]
    nlinarith only [hD]

end Heilbronn.Ten.OppositeCorners
