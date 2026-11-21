module

public import Heilbronn.Ten.Corners.OppositeCornerMixedContainment

/-!
# The normal BF orientation for opposite mixed halves

Sections 4–5 of `n10/hand/C2_OPPOSITE_MIXED.md`. The normal BF
orientation forces both mixed-pair lines into their positive E case.
The resulting products put the two central points too close along the
horizontal direction to have the required signed areas.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

private abbrev σ : ℝ := 93 / 1000
private abbrev c : ℝ := 89 / 100
private abbrev a : ℝ := 93 / 890

/-- Under the normal BF orientation, the upper mixed-pair line cannot
have negative E sign. -/
theorem normal_excludes_negative_E {h b f x y p q : ℝ}
    (hh : 0 < h) (hh₁ : h < 1) (hf : 0 < f) (hf₁ : f < 1) (hfb : f ≤ b)
    (hb₁ : b ≤ 69 / 100)
    (hP : 93 / 1000 ≤ h * p) (hF : 93 / 1000 ≤ f * q - p)
    (hDiff : 2 * (93 / 1000) ≤ (1 - f) * (y - q))
    (hQF : 93 / 1000 ≤ x - f * y)
    (hQB : 93 / 1000 ≤ b - x - (b - f) * y) : False := by
  change σ ≤ h * p at hP
  change σ ≤ f * q - p at hF
  change 2 * σ ≤ (1 - f) * (y - q) at hDiff
  change σ ≤ x - f * y at hQF
  change σ ≤ b - x - (b - f) * y at hQB
  have hb := hf.trans_le hfb
  have hs : 0 < σ := by norm_num
  have hp : σ < p := by
    have hp₀ := pos_of_mul_pos_right (hs.trans_le hP) hh.le
    have hw := mul_lt_mul_of_pos_right hh₁ hp₀
    linarith only [hP, hw]
  have hq : 2 * σ / f < q := by rw [div_lt_iff₀ hf]; nlinarith only [hF, hp]
  have hd : 2 * σ / (1 - f) ≤ y - q := (div_le_iff₀ (sub_pos.mpr hf₁)).2 (by nlinarith only [hDiff])
  have hyy : 2 * σ / f + 2 * σ / (1 - f) < y := by
    have hb := add_lt_add_of_lt_of_le hq hd
    calc
      _ < q + (y - q) := hb
      _ = _ := by ring
  have hy : 2 * σ / b ≤ 1 - y := (div_le_iff₀ hb).2 (by nlinarith only [hQF, hQB])
  have hSum : 2 * σ / f + 2 * σ / (1 - f) + 2 * σ / b < 1 := by
    exact (add_lt_add_of_lt_of_le hyy hy).trans_eq (by ring)
  have hProd : f * (1 - f) ≤ 1 / 4 := by nlinarith only [sq_nonneg (f - 1 / 2)]
  have hMin := div_le_div_of_nonneg_left (show 0 ≤ 2 * σ by positivity)
    (mul_pos hf (sub_pos.mpr hf₁)) hProd
  have e : 2 * σ / f + 2 * σ / (1 - f) = 2 * σ / (f * (1 - f)) := by field_simp; ring
  rw [e] at hSum
  have hMinB := div_le_div_of_nonneg_left (show 0 ≤ 2 * σ by positivity) hb hb₁
  have hbad := (add_le_add hMin hMinB).trans_lt hSum
  norm_num [σ] at hbad

/-- The positive-E mate inequality is incompatible with the two signed
separations of the central-pair line in the normal BF orientation. -/
theorem normal_mate_products_false {h δ x u K L k l t j : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hh₁ : h ≤ 89 / 100) (hδ₁ : δ ≤ 89 / 100)
    (hK : 0 < K) (hL : 0 < L) (hx : 0 ≤ x) (hu : 0 ≤ 1 - u)
    (hT : 0 ≤ t) (hT₁ : t ≤ 1) (hJ : 0 ≤ j) (hJ₁ : j < 1) (hk : k = u - x)
    (hP : h * (93 / 1000) ≤ (h * x - 93 / 1000) * K)
    (hQ : δ * (93 / 1000) ≤ (δ * (1 - u) - 93 / 1000) * L)
    (hsum : 2 * (93 / 1000) ≤ δ * x + h * (1 - u) - K - L)
    (hc₁ : 2 * (93 / 1000) ≤ k - t * l) (hc₂ : 2 * (93 / 1000) ≤ l - j * k) : False := by
  change h ≤ c at hh₁
  change δ ≤ c at hδ₁
  change h * σ ≤ (h * x - σ) * K at hP
  change δ * σ ≤ (δ * (1 - u) - σ) * L at hQ
  change 2 * σ ≤ δ * x + h * (1 - u) - K - L at hsum
  change 2 * σ ≤ k - t * l at hc₁
  change 2 * σ ≤ l - j * k at hc₂
  have ha' : σ / c = a := by norm_num
  have hX : σ ≤ (x - a) * K := by
    have hbound := mul_le_mul_of_nonneg_right (sub_le_sub_left
      (div_le_div_of_nonneg_left (by norm_num : 0 ≤ σ) hh hh₁) x) hK.le
    rw [ha'] at hbound
    apply le_trans _ hbound
    apply le_of_mul_le_mul_left _ hh
    have he : h * ((x - σ / h) * K) = (h * x - σ) * K := by field_simp
    rwa [he]
  have hY : σ ≤ (1 - u - a) * L := by
    have h := mul_le_mul_of_nonneg_right (sub_le_sub_left
      (div_le_div_of_nonneg_left (by norm_num : 0 ≤ σ) hδ hδ₁) (1 - u)) hL.le
    rw [ha'] at h
    apply le_trans _ h
    apply le_of_mul_le_mul_left _ hδ
    have he : δ * ((1 - u - σ / δ) * L) = (δ * (1 - u) - σ) * L := by field_simp
    rwa [he]
  let X := x - a
  let R := 1 - u - a
  have hX₀ : 0 < X := pos_of_mul_pos_left ((by norm_num : 0 < σ).trans_le hX) hK.le
  have hR₀ : 0 < R := pos_of_mul_pos_left ((by norm_num : 0 < σ).trans_le hY) hL.le
  have hsum' : K + L ≤ c * (X + R) := by
    have e : 2 * σ = 2 * c * a := by norm_num
    rw [e] at hsum
    dsimp only [X, R]
    nlinarith only [hsum, mul_le_mul_of_nonneg_right hδ₁ hx, mul_le_mul_of_nonneg_right hh₁ hu]
  have hProd : 4 * σ ≤ (X + R) * (K + L) := by
    have hZ : σ ≤ X * K := hX
    have hW : σ ≤ R * L := hY
    have hp := mul_le_mul hZ hW (by norm_num : 0 ≤ σ) (mul_nonneg hX₀.le hK.le)
    have hprod : σ^2 ≤ (X * L) * (R * K) := by
      calc
        σ^2 ≤ (X * K) * (R * L) := by simpa [pow_two] using hp
        _ = _ := by ring
    have hmean : 2 * σ ≤ X * L + R * K := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith only [hprod, sq_nonneg (X * L - R * K)]
    nlinarith only [hZ, hW, hmean]
  have hDisc : 4 * σ ≤ c * (X + R)^2 := by
    have hp := hProd.trans (mul_le_mul_of_nonneg_left hsum' (add_nonneg hX₀.le hR₀.le))
    nlinarith only [hp]
  have hTJ : 0 < 1 - t * j := by
    have h := mul_le_of_le_one_left hJ hT₁
    linarith only [h, hJ₁]
  have hK' : 0 < k := by
    have he := mul_le_mul_of_nonneg_left hc₂ hT
    have hp : 0 < k * (1 - t * j) := by
      have hs : 0 ≤ t * (2 * σ) := by positivity
      have hσ : 0 < σ := by norm_num
      nlinarith only [he, hc₁, hs, hσ]
    exact pos_of_mul_pos_left hp hTJ.le
  have hl : 0 ≤ l := by
    have h := mul_nonneg hJ hK'.le
    have hs : 0 < σ := by norm_num
    linarith only [hc₂, h, hs]
  have hK₀ : 2 * σ ≤ k := by
    have h := mul_nonneg hT hl
    linarith only [hc₁, h]
  have hW : X + R ≤ 1 - 2 * σ - 2 * a := by dsimp only [X, R]; linarith only [hK₀, hk]
  have hSq := pow_le_pow_left₀ (add_nonneg hX₀.le hR₀.le) hW 2
  have hp := hDisc.trans (mul_le_mul_of_nonneg_left hSq (by norm_num : 0 ≤ c))
  norm_num [σ, c, a] at hp

end Heilbronn.Ten.OppositeCorners
