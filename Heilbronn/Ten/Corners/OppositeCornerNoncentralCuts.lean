module

public import Heilbronn.Ten.Corners.OppositeCornerMixedHalf

/-!
# Corner cuts and empty fans for noncentral points

Sections 1–4 of `n10/hand/C2_NONCENTRAL_CUT.md`. The same-corner cut
reduces to a polynomial on a short interval. The fan bound is a
separate cubic inequality in the corresponding contact coordinate.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

private abbrev σ : ℝ := 93 / 1000
private abbrev c : ℝ := 89 / 100

private theorem mean_le_sum {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : a^2 = x * y) :
    2 * a ≤ x + y := by
  apply le_of_sq_le_sq _ (add_nonneg hx hy)
  nlinarith only [h, sq_nonneg (x - y)]

private theorem sqrt_contact_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx₁ : x ≤ 1) (hy₁ : y ≤ 1) :
    Real.sqrt (x * y) + Real.sqrt ((1 - x) * (1 - y)) ≤ 1 := by
  let a := Real.sqrt (x * y)
  let b := Real.sqrt ((1 - x) * (1 - y))
  have ha : a^2 = x * y := Real.sq_sqrt (mul_nonneg hx hy)
  have hb : b^2 = (1 - x) * (1 - y) := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hx₁) (sub_nonneg.mpr hy₁))
  have hc : (a * b)^2 = (x * (1 - y)) * (y * (1 - x)) := by rw [mul_pow, ha, hb]; ring
  have ham := mean_le_sum (mul_nonneg hx (sub_nonneg.mpr hy₁)) (mul_nonneg hy (sub_nonneg.mpr hx₁)) hc
  change a + b ≤ _
  exact le_of_sq_le_sq (by nlinarith only [ha, hb, ham]) (by norm_num)

private theorem corner_cut_product {h b x y u v J X Y : ℝ}
    (hh : 0 < h) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hJ : 0 < J) (hX : 0 < X) (hXY : X < Y)
    (hJ₂ : J^2 = h * b) (hX₂ : X^2 = x * v) (hY₂ : Y^2 = y * u)
    (hH : σ ≤ h * (u - x) - (y * u - x * v)) (hB : σ ≤ b * (y - v) - (y * u - x * v)) :
    σ ≤ (Y - X) * (J - X - Y) := by
  let U := σ + Y^2 - X^2
  have hU : 0 < U := by
    have hw := pow_lt_pow_left₀ hXY hX.le (by decide : 2 ≠ 0)
    dsimp [U, σ]
    linarith only [hw]
  have hHu : U ≤ h * (u - x) := by dsimp [U]; nlinarith only [hH, hX₂, hY₂]
  have hBv : U ≤ b * (y - v) := by dsimp [U]; nlinarith only [hB, hX₂, hY₂]
  have hux : 0 ≤ u - x := (pos_of_mul_pos_right (hU.trans_le hHu) hh.le).le
  have hyv : 0 ≤ y - v := (pos_of_mul_pos_right (hU.trans_le hBv) hb.le).le
  have hprod : (X * Y)^2 = (u * v) * (x * y) := by rw [mul_pow, hX₂, hY₂]; ring
  have hmean := mean_le_sum (mul_nonneg hu hv) (mul_nonneg hx hy) hprod
  have hv' : (u - x) * (y - v) ≤ (Y - X)^2 := by nlinarith only [hmean, hX₂, hY₂]
  have hsq : U^2 ≤ (J * (Y - X))^2 := calc
    U^2 ≤ (h * (u - x)) * (b * (y - v)) := by
      simpa [pow_two] using mul_le_mul hHu hBv hU.le (mul_nonneg hh.le hux)
    _ = J^2 * ((u - x) * (y - v)) := by rw [hJ₂]; ring
    _ ≤ J^2 * (Y - X)^2 := mul_le_mul_of_nonneg_left hv' (sq_nonneg J)
    _ = _ := (mul_pow _ _ _).symm
  have hU' := le_of_sq_le_sq hsq (mul_nonneg hJ.le (sub_nonneg.mpr hXY.le))
  dsimp [U] at hU'
  nlinarith only [hU']

private theorem corner_cut_contact_lower {J X Y : ℝ} (hJ : 0 < J)
    (hXY : X < Y) (hHX : σ ≤ J * X) (hcut : σ ≤ (Y - X) * (J - X - Y)) :
    83 / 100 < J := by
  have hJXY : 0 < J - X - Y :=
    pos_of_mul_pos_right ((by norm_num : 0 < σ).trans_le hcut) (sub_nonneg.mpr hXY.le)
  have hJX : 0 < J / 2 - X := by linarith only [hJXY, hXY]
  have h₁ : σ ≤ (J / 2 - X)^2 := by
    dsimp [σ] at *
    nlinarith only [hcut, sq_nonneg (Y - J / 2)]
  have h₂ : J * (J / 2 - X) ≤ J^2 / 2 - σ := by
    dsimp [σ] at *
    nlinarith only [hHX]
  have h₃ := pow_le_pow_left₀ (mul_nonneg hJ.le hJX.le) h₂ 2
  have h₄ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg J)
  have hdisc : 0 ≤ (J^2 - 2 * σ)^2 - 4 * σ * J^2 := by
    dsimp [σ] at *
    nlinarith only [h₃, h₄]
  by_contra! hbad
  have hlow : 2 * σ ≤ J^2 := by
    have hp := mul_pos hJ hJX
    nlinarith only [hp, hHX]
  have hhigh := pow_le_pow_left₀ hJ.le hbad 2
  have hpos := mul_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr hhigh)
  dsimp [σ] at *
  nlinarith only [hpos, hdisc, hlow, hhigh]

private def noncentralPolynomial (J : ℝ) : ℝ :=
  -J^5 + 3 * J^4 + (4 * σ - 3) * J^3 + (2 * σ^2 - 6 * σ + 1) * J^2 +
    (2 * σ - 2 * σ^2) * J + 2 * σ^2 - σ^3

private theorem noncentralPolynomial_pos {J : ℝ} (hJ₀ : 83 / 100 ≤ J) (hJ₁ : J ≤ c) :
    0 < noncentralPolynomial J := by
  let z := J - 21 / 25
  have hz : -1 / 100 ≤ z := by dsimp [z]; linarith only [hJ₀]
  have hz₁ : z ≤ 1 / 20 := by dsimp [z, c] at *; linarith only [hJ₁]
  have hzz : z^2 ≤ 1 / 400 := by
    have hw := mul_nonneg (show 0 ≤ 1 / 20 + z by linarith only [hz]) (sub_nonneg.mpr hz₁)
    nlinarith only [hw]
  have hzzz : z^3 ≤ 1 / 8000 := by
    nlinarith only [mul_le_mul_of_nonneg_right hz₁ (sq_nonneg z), hzz]
  have he : noncentralPolynomial J =
      300087 / 5000000000 + (5793 / 12500000) * z +
        z^2 * (305249 / 500000 + (99 / 250) * z - (6 / 5) * z^2 - z^3) := by
    unfold noncentralPolynomial
    dsimp [z, σ]
    ring
  have hw : 0 ≤ 305249 / 500000 + (99 / 250 : ℝ) * z - (6 / 5) * z^2 - z^3 := by
    linarith only [hz, hzz, hzzz]
  rw [he]
  nlinarith only [hz, mul_nonneg (sq_nonneg z) hw]

private def cornerCut (J X Y : ℝ) : ℝ := (Y - X) * (J - X - Y)

private theorem noncentral_cut_core {J X Y : ℝ} (hJ₁ : J ≤ c) (hJ₂ : 0 < 1 - J - σ)
    (hJ : 0 < J) (hXY : X < Y) (hHX : σ ≤ J * X)
    (hHY : σ * (1 - J^2) ≤ Y * (J * (1 - J - σ)))
    (hCut : σ ≤ cornerCut J X Y) : False := by
  have hJ₀ := corner_cut_contact_lower hJ hXY hHX hCut
  let x₀ := σ / J
  let y₀ := σ * (1 - J^2) / (J * (1 - J - σ))
  have hx₀ : x₀ ≤ X := (div_le_iff₀ hJ).mpr (by nlinarith only [hHX])
  have hy₀ : y₀ ≤ Y := (div_le_iff₀ (mul_pos hJ hJ₂)).mpr hHY
  have hJXY : X + Y < J := by
    have hs := (by norm_num : 0 < σ).trans_le hCut
    unfold cornerCut at hs
    have h := pos_of_mul_pos_right hs (sub_nonneg.mpr hXY.le)
    linarith only [h]
  have hW : 0 < J^3 - (1 + σ) * J^2 + 2 * σ := by
    let z := J - 83 / 100
    have hz : 0 ≤ z := sub_nonneg.mpr hJ₀.le
    have h₃ := mul_nonneg hz (sq_nonneg z)
    dsimp [z, σ] at *
    nlinarith only [hz, sq_nonneg (J - 83 / 100), h₃]
  have hy₂ : J / 2 < y₀ := by
    dsimp [y₀]
    rw [lt_div_iff₀ (mul_pos hJ hJ₂)]
    dsimp [σ] at hW ⊢
    nlinarith only [hW]
  have hXmono : cornerCut J X Y ≤ cornerCut J x₀ Y := by
    unfold cornerCut
    have hfac : 0 ≤ J - X - x₀ := by linarith only [hJXY, hXY, hx₀]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx₀) hfac]
  have hYmono : cornerCut J x₀ Y ≤ cornerCut J x₀ y₀ := by
    unfold cornerCut
    have hfac : 0 ≤ Y + y₀ - J := by linarith only [hy₀, hy₂]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy₀) hfac]
  have he : σ - cornerCut J x₀ y₀ = σ * noncentralPolynomial J / (J^2 * (1 - J - σ)^2) := by
    have expand (s j : ℝ) (hj : j ≠ 0) (hd : 1 - j - s ≠ 0) :
        s - cornerCut j (s / j) (s * (1 - j^2) / (j * (1 - j - s))) =
          s * (-j^5 + 3 * j^4 + (4 * s - 3) * j^3 + (2 * s^2 - 6 * s + 1) * j^2 +
            (2 * s - 2 * s^2) * j + 2 * s^2 - s^3) / (j^2 * (1 - j - s)^2) := by
      unfold cornerCut
      field_simp
      ring
    exact expand σ J hJ.ne' hJ₂.ne'
  have hp := noncentralPolynomial_pos hJ₀.le hJ₁
  have hs : 0 < σ - cornerCut J x₀ y₀ := by rw [he]; positivity
  exact (not_le_of_gt (sub_pos.mp hs)) (hCut.trans (hXmono.trans hYmono))

/-- Opposite-half cell-I points cannot put both side contacts on the
positive side of their joining line. -/
theorem noncentral_cut_false {h b f d x y u v : ℝ}
    (hh : 0 < h) (hb : 0 < b) (hh₁ : h ≤ 89 / 100) (hb₁ : b ≤ 89 / 100)
    (hf : 0 < f) (hd : 0 < d) (hf₁ : f < 1) (hd₁ : d < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hxy : x < y) (hvu : v < u)
    (hA : 93 / 1000 ≤ (1 - h) * (1 - f)) (hE : 93 / 1000 ≤ (1 - b) * (1 - d))
    (hhx : 93 / 1000 ≤ h * x) (hbv : 93 / 1000 ≤ b * v)
    (hfy : 93 / 1000 ≤ f * y - x) (hdu : 93 / 1000 ≤ d * u - v)
    (hH : 93 / 1000 ≤ h * (u - x) - (y * u - x * v))
    (hB : 93 / 1000 ≤ b * (y - v) - (y * u - x * v)) : False := by
  let J := Real.sqrt (h * b)
  let R := Real.sqrt (f * d)
  let X := Real.sqrt (x * v)
  let Y := Real.sqrt (y * u)
  let K := Real.sqrt ((1 - h) * (1 - b))
  let D := Real.sqrt ((1 - f) * (1 - d))
  have hs : 0 < σ := by norm_num
  have hx' := pos_of_mul_pos_right (hs.trans_le hhx) hh.le
  have hv' := pos_of_mul_pos_right (hs.trans_le hbv) hb.le
  have hJ : 0 < J := Real.sqrt_pos.2 (mul_pos hh hb)
  have hR : 0 < R := Real.sqrt_pos.2 (mul_pos hf hd)
  have hX : 0 < X := Real.sqrt_pos.2 (mul_pos hx' hv')
  have hY : 0 < Y := Real.sqrt_pos.2 (mul_pos (hx'.trans hxy) (hv'.trans hvu))
  have hJ₂ : J^2 = h * b := Real.sq_sqrt (mul_nonneg hh.le hb.le)
  have hR₂ : R^2 = f * d := Real.sq_sqrt (mul_nonneg hf.le hd.le)
  have hX₂ : X^2 = x * v := Real.sq_sqrt (mul_nonneg hx hv)
  have hY₂ : Y^2 = y * u := Real.sq_sqrt (mul_nonneg hy hu)
  have hXY : X < Y := Real.sqrt_lt_sqrt (mul_nonneg hx hv)
    ((mul_lt_mul_of_pos_left hvu hx').trans_le (mul_le_mul_of_nonneg_right hxy.le hu))
  have hCut := corner_cut_product hh hb hx hy hu hv hJ hX hXY hJ₂ hX₂ hY₂ hH hB
  have hHX : σ ≤ J * X := by
    apply le_of_sq_le_sq _ (mul_nonneg hJ.le hX.le)
    rw [mul_pow, hJ₂, hX₂]
    have hw := mul_le_mul hhx hbv hs.le (mul_nonneg hh.le hx)
    dsimp [σ] at *
    nlinarith only [hw]
  have hYF : X + σ ≤ R * Y := by
    apply le_of_sq_le_sq _ (mul_nonneg hR.le hY.le)
    rw [mul_pow, hR₂, hY₂]
    have hfx : x + σ ≤ f * y := by dsimp [σ]; linarith only [hfy]
    have hdv : v + σ ≤ d * u := by dsimp [σ]; linarith only [hdu]
    have hw := mul_le_mul hfx hdv (add_nonneg hv hs.le) (mul_nonneg hf.le hy)
    have hmean := mean_le_sum hx hv hX₂
    nlinarith only [hX₂, hw, mul_le_mul_of_nonneg_left hmean hs.le]
  have hh₂ := hh₁.trans (by norm_num : (89 / 100 : ℝ) ≤ 1)
  have hb₂ := hb₁.trans (by norm_num : (89 / 100 : ℝ) ≤ 1)
  have hK₂ : K^2 = (1 - h) * (1 - b) := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hh₂) (sub_nonneg.mpr hb₂))
  have hD₂ : D^2 = (1 - f) * (1 - d) := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hf₁.le) (sub_nonneg.mpr hd₁.le))
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hAnchor : σ ≤ K * D := by
    apply le_of_sq_le_sq _ (mul_nonneg hK hD)
    rw [mul_pow, hK₂, hD₂]
    have hp := mul_le_mul hA hE hs.le (mul_nonneg (sub_nonneg.mpr hh₂) (sub_nonneg.mpr hf₁.le))
    dsimp [σ] at *
    nlinarith only [hp]
  have hKJ : K ≤ 1 - J := by
    have hk : J + K ≤ 1 := sqrt_contact_sum hh.le hb.le hh₂ hb₂
    linarith only [hk]
  have hDR : D ≤ 1 - R := by
    have hd : R + D ≤ 1 := sqrt_contact_sum hf.le hd.le hf₁.le hd₁.le
    linarith only [hd]
  have hKR := hAnchor.trans (mul_le_mul hKJ hDR hD (hK.trans hKJ))
  have hJcap : J ≤ c := by
    apply le_of_sq_le_sq _ (by norm_num : 0 ≤ c)
    rw [hJ₂]
    have hw := mul_le_mul hh₁ hb₁ hb.le (show 0 ≤ (89 / 100 : ℝ) by norm_num)
    dsimp [c]
    nlinarith only [hw]
  have hJσ : 0 < 1 - J - σ := by
    have hn := mul_pos (show 0 < 1 - J by dsimp [c] at hJcap; linarith only [hJcap]) hR
    nlinarith only [hKR, hn]
  have hRY : R * (1 - J) ≤ 1 - J - σ := by nlinarith only [hKR]
  have hL := mul_le_mul_of_nonneg_left hYF
    (show 0 ≤ J * (1 - J) by exact mul_nonneg hJ.le (hK.trans hKJ))
  have hL' := mul_le_mul_of_nonneg_left hHX (hK.trans hKJ)
  have hU := mul_le_mul_of_nonneg_left hRY (mul_nonneg hY.le hJ.le)
  apply noncentral_cut_core hJcap hJσ hJ hXY hHX _ hCut
  nlinarith only [hL, hL', hU]

/-- The inner fan triangle at a noncentral lower point has doubled area
below the three-triangle occupancy threshold. -/
theorem noncentral_lower_fan_bound {h b d u v : ℝ}
    (hh : 0 < h) (hb : 0 < b) (hh₁ : h ≤ 89 / 100) (hb₁ : b < 1)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hA : 93 / 1000 ≤ (1 - b) * (1 - d))
    (hV : 93 / 1000 ≤ b * v) (hD : 93 / 1000 ≤ d * u - v) :
    h * b - h * u - b * v < 3 * (93 / 1000) := by
  by_contra! hbad
  have hs : 0 < σ := by norm_num
  have hv : σ / b ≤ v := by
    rw [div_le_iff₀ hb]
    dsimp [σ]
    nlinarith only [hV]
  have hlim : u ≤ b - 4 * σ / c := by
    have hw : 4 * σ / h ≤ b - u := by
      rw [div_le_iff₀ hh]
      dsimp [σ]
      nlinarith only [hV, hbad]
    have hlt := div_le_div_of_nonneg_left (by norm_num : 0 ≤ 4 * σ) hh hh₁
    linarith only [hw, hlt]
  have hdlim : d ≤ 1 - σ / (1 - b) := by
    have hw : σ / (1 - b) ≤ 1 - d := (div_le_iff₀ (sub_pos.mpr hb₁)).mpr (by
      dsimp [σ]; nlinarith only [hA])
    linarith only [hw]
  have hF : 0 ≤ (1 - σ / (1 - b)) * (b - 4 * σ / c) - σ * (1 + 1 / b) := by
    have hdu := mul_le_mul hdlim hlim hu (hd.trans hdlim)
    have hNeed : σ * (1 + 1 / b) ≤ d * u := by
      rw [mul_add, mul_one, mul_one_div]
      dsimp [σ] at *
      linarith only [hD, hv]
    exact sub_nonneg.mpr (hNeed.trans hdu)
  have he : b * (1 - b) * ((1 - σ / (1 - b)) * (b - 4 * σ / c) - σ * (1 + 1 / b)) =
      -(445000 * b^3 - 631000 * b^2 + 168702 * b + 41385) / 445000 := by
    dsimp [σ, c]
    field_simp
    ring
  have he' := mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hb₁.le)) hF
  rw [he] at he'
  let z := b - 39 / 50
  have hz : -39 / 50 ≤ z := by dsimp [z]; linarith only [hb]
  have hnon := mul_nonneg (sq_nonneg z) (show 0 ≤ z + 39 / 50 by linarith only [hz])
  have hsq := sq_nonneg (z - 861 / 31600)
  dsimp [z] at *
  nlinarith only [he', hnon, hsq]

end Heilbronn.Ten.OppositeCorners
