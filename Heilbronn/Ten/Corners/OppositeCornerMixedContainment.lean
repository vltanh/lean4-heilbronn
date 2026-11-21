module

public import Heilbronn.Ten.Corners.OppositeCornerMixedHalf
public import Heilbronn.Ten.Corners.OppositeCornerMixedCross

/-!
# Universal containment of the noncentral point

The estimates of `n10/hand/C2_MIXED_CORNER.md` use only the projection
overlap and a mixed upper half, including when the other mixed half
has its noncentral point toward the opposite corner.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

open Nine.OppositeCorners

private abbrev σ : ℝ := 93 / 1000
private abbrev a : ℝ := 69 / 100
private abbrev c : ℝ := 89 / 100
private abbrev t : ℝ := 15717 / 100000

private theorem amgm_sq {x y C M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hUpper : x + y ≤ C) (hLower : M ≤ x * y) : 4 * M ≤ C^2 := by
  have hxysq := pow_le_pow_left₀ (add_nonneg hx hy) hUpper 2
  nlinarith only [hxysq, hLower, sq_nonneg (x - y)]

private theorem first_universal {h b f x y : ℝ} (hh : a < h) (hf : 0 < f)
    (hfb : f ≤ b) (hβ₀ : 0 < 1 - f) (hβ₁ : 1 - f ≤ a)
    (hL : σ ≤ f * y - x) (hE : 3 * σ ≤ (1 - f) * (1 - y)) :
    h * x + b * y - h * b < σ := by
  let β := 1 - f
  let Y := 1 - 3 * σ / β
  change 0 < β at hβ₀
  have hy : y ≤ Y := by
    dsimp [Y]
    have h := (div_le_iff₀ hβ₀).2 (show 3 * σ ≤ (1 - y) * β by simpa only [mul_comm] using hE)
    linarith only [h]
  have hh₀ : 0 < h := (by norm_num : 0 < a).trans hh
  have hb₀ : 0 < b := hf.trans_le hfb
  have hxy := mul_le_mul_of_nonneg_left (show x ≤ f * y - σ by linarith only [hL]) hh₀.le
  have hY := mul_le_mul_of_nonneg_left hy (show 0 ≤ h * f + b by positivity)
  have hBound : h * x + b * y - h * b ≤ (h * f + b) * Y - h * σ - h * b := by
    nlinarith only [hxy, hY]
  have hfac : 0 ≤ h - Y := by
    have hlo := div_le_div_of_nonneg_left (show 0 ≤ 3 * σ by norm_num) hβ₀ hβ₁
    dsimp [Y, σ, a, β] at *
    linarith only [hlo, hh]
  have hG : (h * f + b) * Y - h * σ - h * b ≤ (h * f + f) * Y - h * σ - h * f := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hfb) hfac]
  have hf' : f = 1 - β := by dsimp [β]; ring
  have he : σ - ((h * f + f) * Y - h * σ - h * f) =
      β - 1 + (1 + h) * σ * (3 / β - 2) := by
    rw [hf']
    dsimp only [Y]
    field_simp
    ring
  have ht : t ≤ (1 + h) * σ := by dsimp [a, σ, t] at *; linarith only [hh]
  have hβ' : 0 ≤ 3 / β - 2 := by
    rw [sub_nonneg, le_div_iff₀ hβ₀]
    dsimp [a] at hβ₁
    linarith only [hβ₁]
  have hpos : 0 < β - 1 + t * (3 / β - 2) := by
    by_contra! hn
    have hsum : β + 3 * t / β ≤ 1 + 2 * t := by
      have e : 3 * t / β = t * (3 / β) := by ring
      rw [e]
      linarith only [hn]
    have hprod : 3 * t ≤ β * (3 * t / β) := by
      have e : β * (3 * t / β) = 3 * t := by field_simp
      exact e.ge
    have h := amgm_sq hβ₀.le (show 0 ≤ 3 * t / β by positivity) hsum hprod
    norm_num [t] at h
  have hupper : (h * f + f) * Y - h * σ - h * f < σ := by
    apply sub_pos.mp
    rw [he]
    linarith only [hpos, mul_le_mul_of_nonneg_right ht hβ']
  exact hBound.trans_lt (hG.trans_lt hupper)

private def coordinateEnvelope (h z : ℝ) : ℝ := 1 - σ / h - z / h - σ / z
private def areaEnvelope (h f z : ℝ) : ℝ :=
  (h + f - h * f) * (1 - (z + σ) / h) - (h + f) * σ / z

private theorem envelope_y_lt {h z : ℝ} (hh : σ < h) (hh₁ : h < 1) (hz : 0 < z) :
    coordinateEnvelope h z + (z + σ) < h := by
  have hs : 0 < σ := by norm_num
  have h₀ := hs.trans hh
  have hi : 0 < 1 - h := sub_pos.mpr hh₁
  by_contra! hn
  have hd : (1 - h) / h * z + σ / z ≤ (1 - h) * (1 - σ / h) := by
    unfold coordinateEnvelope at hn
    rw [show (1 - h) / h * z = z / h - z by field_simp,
      show (1 - h) * (1 - σ / h) = 1 - h - σ / h + σ by field_simp; ring]
    linarith only [hn]
  have hprod : σ * (1 - h) / h ≤ ((1 - h) / h * z) * (σ / z) := by field_simp; exact le_rfl
  have hdisc := amgm_sq (show 0 ≤ (1 - h) / h * z by positivity)
    (show 0 ≤ σ / z by positivity) hd hprod
  have hf : 0 ≤ 1 - σ / h := by rw [sub_nonneg, div_le_iff₀ h₀, one_mul]; exact hh.le
  have hf₁ : 1 - σ / h ≤ 1 := by
    exact sub_le_self _ (div_nonneg hs.le h₀.le)
  have hhprod : h * (1 - h) ≤ (1 / 4 : ℝ) := by nlinarith only [sq_nonneg (h - 1 / 2)]
  have hsq : h * (1 - h) * (1 - σ / h)^2 ≤ 1 / 4 := by
    have hs := pow_le_pow_left₀ hf hf₁ 2
    have hp := mul_le_mul_of_nonneg_left hs (mul_nonneg h₀.le hi.le)
    nlinarith only [hp, hhprod]
  have hdisc' := mul_le_mul_of_nonneg_left hdisc (show 0 ≤ h / (1 - h) by positivity)
  have e₁ : h / (1 - h) * (4 * (σ * (1 - h) / h)) = 4 * σ := by field_simp
  have e₂ : h / (1 - h) * ((1 - h) * (1 - σ / h))^2 =
      h * (1 - h) * (1 - σ / h)^2 := by
    have expand (h s : ℝ) (h₀ : h ≠ 0) (h₁ : 1 - h ≠ 0) :
        h / (1 - h) * ((1 - h) * (1 - s / h))^2 = h * (1 - h) * (1 - s / h)^2 := by field_simp
    exact expand h σ h₀.ne' hi.ne'
  rw [e₁, e₂] at hdisc'
  have h := hdisc'.trans hsq
  norm_num [σ] at h

private theorem areaEnvelope_anti_f {h f f' z : ℝ} (hh : σ < h) (hh₁ : h < 1)
    (hz : 0 < z) (hf : f ≤ f') : areaEnvelope h f' z ≤ areaEnvelope h f z := by
  have he : areaEnvelope h f z - areaEnvelope h f' z =
      (f' - f) * (h - coordinateEnvelope h z - (z + σ)) := by
    have h₀ : 0 < h := (by norm_num : 0 < σ).trans hh
    unfold areaEnvelope coordinateEnvelope
    field_simp
    ring
  have hneg := envelope_y_lt hh hh₁ hz
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr hf) (by linarith only [hneg]))

private theorem areaEnvelope_mono_h {h h' f z : ℝ}
    (hh : 0 < h) (hh' : h ≤ h') (hc : h' ≤ c) (hf₀ : 0 ≤ f) (hf : f ≤ 2 / 3)
    (hz : 2 * σ ≤ z) : areaEnvelope h f z ≤ areaEnvelope h' f z := by
  have hs : 0 < σ := by norm_num
  have hz₀ : 0 < z := (by positivity : 0 < 2 * σ).trans_le hz
  have hh₀ := hh.trans_le hh'
  have hc₀ : 0 < c := by norm_num
  have hhh : h * h' ≤ c * c := mul_le_mul (hh'.trans hc) hc hh₀.le hc₀.le
  have hdiv : 3 * σ / (c * c) ≤ (z + σ) / (h * h') :=
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 3 * σ) (mul_pos hh hh₀) hhh).trans
      (div_le_div_of_nonneg_right (by linarith only [hz]) (mul_nonneg hh.le hh₀.le))
  have hzdiv : σ / z ≤ 1 / 2 := (div_le_iff₀ hz₀).2 (by dsimp [σ] at hz ⊢; linarith only [hz])
  have hfac : 0 ≤ 1 - f + f * ((z + σ) / (h * h')) - σ / z := by
    have hd := mul_le_mul_of_nonneg_left hdiv hf₀
    dsimp [σ, c] at *
    linarith only [hd, hzdiv, hf]
  have he : areaEnvelope h' f z - areaEnvelope h f z =
      (h' - h) * (1 - f + f * ((z + σ) / (h * h')) - σ / z) := by
    unfold areaEnvelope
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr hh') hfac)

private def lowerContact (h : ℝ) : ℝ := 2 * σ + 2 * σ / h

private theorem area_first_interval {h f z : ℝ} (hh : σ < h) (hhu : h ≤ 83 / 100)
    (hf : lowerContact h ≤ f) (hz : 2 * σ ≤ z) : areaEnvelope h f z < σ := by
  have h₀ : 0 < h := (by norm_num : 0 < σ).trans hh
  have hh₁ : h < 1 := hhu.trans_lt (by norm_num)
  have hz' : 0 < z := (by norm_num : 0 < 2 * σ).trans_le hz
  let f₀ := lowerContact (83 / 100)
  have hf' : f₀ ≤ f := by
    unfold lowerContact at hf
    dsimp [f₀, lowerContact]
    exact (add_le_add_right (div_le_div_of_nonneg_left (by norm_num : 0 ≤ 2 * σ) h₀ hhu) _).trans hf
  have hTop := (areaEnvelope_anti_f hh hh₁ hz' hf').trans
    (areaEnvelope_mono_h h₀ hhu (by norm_num) (by norm_num [f₀, lowerContact, σ])
      (by norm_num [f₀, lowerContact, σ]) hz)
  suffices H : areaEnvelope (83 / 100) f₀ z < σ from hTop.trans_lt H
  let hh₀ : ℝ := 83 / 100
  let D₀ := hh₀ + f₀ - hh₀ * f₀
  let U := D₀ * (1 - σ / hh₀)
  let V := σ * D₀ * (hh₀ + f₀) / hh₀
  let X := D₀ * z / hh₀
  let Y := (hh₀ + f₀) * σ / z
  change areaEnvelope hh₀ f₀ z < _
  have eT : areaEnvelope hh₀ f₀ z = U - X - Y := by
    unfold areaEnvelope
    dsimp only [U, X, Y, D₀]
    ring
  have eV : X * Y = V := by
    dsimp only [X, Y, V]
    field_simp
  have hX : 0 ≤ X := by
    have hD : 0 ≤ D₀ := by norm_num [hh₀, D₀, f₀, lowerContact, σ]
    dsimp only [X]
    positivity
  have hY : 0 ≤ Y := by
    dsimp only [Y]
    exact div_nonneg (by norm_num [hh₀, f₀, lowerContact, σ]) hz'.le
  by_contra! hn
  rw [eT] at hn
  have hsum : X + Y ≤ U - σ := by linarith only [hn]
  have h := amgm_sq hX hY hsum eV.ge
  norm_num [V, U, hh₀, f₀, D₀, lowerContact, σ] at h

private def limitingWidth (h : ℝ) : ℝ := 3 * σ^2 / (1 - h - σ)

private theorem second_envelope_at_limit {h : ℝ} (hh : 83 / 100 ≤ h) (hh' : h ≤ 17 / 20) :
    areaEnvelope h (lowerContact h) (limitingWidth h) < σ := by
  have h₀ : 0 < h := by linarith only [hh]
  have hd : 0 < 1 - h - σ := by dsimp [σ]; linarith only [hh']
  let P := 250000000000 * h^5 - 350223500000 * h^4 + 104548000000 * h^3 -
    20978504853 * h^2 + 25279678500 * h + 1430951103
  have he : (σ - areaEnvelope h (lowerContact h) (limitingWidth h)) *
      (69750000 * h^2 * (907 - 1000 * h)) = P := by
    unfold areaEnvelope lowerContact limitingWidth
    have e : (h + (2 * σ + 2 * σ / h)) * σ / (3 * σ^2 / (1 - h - σ)) =
        (h + (2 * σ + 2 * σ / h)) * (1 - h - σ) / (3 * σ) := by
      have clear (s h : ℝ) (hs : s ≠ 0) (hh : h ≠ 0) (hd : 1 - h - s ≠ 0) :
          (h + (2 * s + 2 * s / h)) * s / (3 * s^2 / (1 - h - s)) =
          (h + (2 * s + 2 * s / h)) * (1 - h - s) / (3 * s) := by field_simp
      exact clear σ h (by norm_num) h₀.ne' hd.ne'
    rw [e]
    have expand (s h d : ℝ) (hs : s ≠ 0) (hh : h ≠ 0) (hd : d ≠ 0) :
        (s - ((h + (2 * s + 2 * s / h) - h * (2 * s + 2 * s / h)) *
          (1 - (3 * s^2 / d + s) / h) - (h + (2 * s + 2 * s / h)) * d / (3 * s))) *
          (h^2 * d * (3 * s)) =
        s * h^2 * d * (3 * s) - (h^2 * (1 - 2 * s) + 2 * s) *
          (h * d - 3 * s^2 - s * d) * (3 * s) + (h^2 + 2 * s * h + 2 * s) * h * d^2 := by
      field_simp
      ring
    have hpoly := congrArg (fun x : ℝ => 250000000000 * x)
      (expand σ h (1 - h - σ) (by norm_num) h₀.ne' hd.ne')
    dsimp [σ, P] at *
    convert hpoly using 1
    all_goals ring
  let z := h - 5 / 6
  have hz : -1 / 300 ≤ z := by dsimp [z]; linarith only [hh]
  have hell : P = 250000000000 * z^5 + (2074329500000 / 3) * z^4 +
      (6059227000000 / 9) * z^3 + (6152926618969 / 27) * z^2 +
      (19249553345 / 81) * z + 4167656341 / 972 := by unfold P z; ring
  have hP : 0 < P := by
    rw [hell]
    rcases le_total 0 z with hz₀ | hz₀
    · positivity
    · have hzpos : 0 ≤ -z := neg_nonneg.mpr hz₀
      have hzb : -z ≤ 1 / 300 := by linarith only [hz]
      have h₅ := pow_le_pow_left₀ hzpos hzb 5
      have h₃ := pow_le_pow_left₀ hzpos hzb 3
      nlinarith only [h₅, h₃, sq_nonneg z, pow_nonneg (sq_nonneg z) 2, hz]
  rw [← he] at hP
  have hD : 0 < 907 - 1000 * h := by dsimp [σ] at hd; linarith only [hd]
  exact sub_pos.mp (pos_of_mul_pos_left hP (by positivity))

private theorem second_area_bound {h f z : ℝ} (hh : 83 / 100 ≤ h) (hh' : h ≤ 17 / 20)
    (hf : lowerContact h ≤ f) (hz : limitingWidth h ≤ z) : areaEnvelope h f z < σ := by
  have hh₀ : 0 < h := by linarith only [hh]
  have hσh : σ < h := by dsimp [σ]; linarith only [hh]
  have hh₁ : h < 1 := by linarith only [hh']
  have hd : 0 < 1 - h - σ := by dsimp [σ]; linarith only [hh']
  let z₀ := limitingWidth h
  let f₀ := lowerContact h
  let D₀ := h + f₀ - h * f₀
  have hz₀ : 0 < z₀ := by dsimp [z₀, limitingWidth]; positivity
  have hz' : 0 < z := hz₀.trans_le hz
  have hf₀pos : 0 < f₀ := by dsimp [f₀, lowerContact]; positivity
  have hf₀lo : (2 / 5 : ℝ) ≤ f₀ := by
    have h := div_le_div_of_nonneg_left (show 0 ≤ 2 * σ by norm_num) hh₀ hh'
    dsimp [f₀, lowerContact, σ] at *
    linarith only [h]
  have hf₀hi : f₀ ≤ 411 / 1000 := by
    have h := div_le_div_of_nonneg_left (show 0 ≤ 2 * σ by norm_num) (by norm_num : 0 < (83 / 100 : ℝ)) hh
    dsimp [f₀, lowerContact, σ] at *
    linarith only [h]
  have hD : (89 / 100 : ℝ) ≤ D₀ := by
    dsimp only [D₀]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 1 - f₀ by linarith only [hf₀hi]),
      mul_nonneg (sub_nonneg.mpr hf₀lo) (show 0 ≤ (1 : ℝ) - 83 / 100 by norm_num)]
  have hzlo : (25947 / 77000 : ℝ) ≤ z₀ := by
    have hZ := div_le_div_of_nonneg_left (show 0 ≤ 3 * σ^2 by positivity) hd
      (show 1 - h - σ ≤ 1 - 83 / 100 - σ by linarith only [hh])
    norm_num [z₀, limitingWidth, σ] at hZ ⊢
    exact hZ
  have hp : σ * h * (h + f₀) ≤ D₀ * (z * z₀) := by
    have hU := mul_le_mul hh' (show h + f₀ ≤ 1261 / 1000 by linarith only [hh', hf₀hi])
      (show 0 ≤ h + f₀ by positivity) (by norm_num)
    have hL := mul_le_mul hzlo (hzlo.trans hz) (by norm_num : 0 ≤ (25947 / 77000 : ℝ)) hz₀.le
    have hB := mul_le_mul hD hL (by positivity : 0 ≤ (25947 / 77000 : ℝ) * (25947 / 77000))
      (show 0 ≤ D₀ by linarith only [hD])
    have hR := mul_le_mul_of_nonneg_left hU (show 0 ≤ σ by norm_num)
    dsimp [σ] at *
    nlinarith only [hR, hB]
  have hcoeff : (h + f₀) * σ / (z * z₀) ≤ D₀ / h := by
    rw [div_le_div_iff₀ (mul_pos hz' hz₀) hh₀]
    nlinarith only [hp]
  have he : areaEnvelope h f₀ z - areaEnvelope h f₀ z₀ =
      (z - z₀) * ((h + f₀) * σ / (z * z₀) - D₀ / h) := by
    unfold areaEnvelope
    dsimp only [D₀]
    field_simp
    ring
  have hMono : areaEnvelope h f₀ z ≤ areaEnvelope h f₀ z₀ :=
    sub_nonpos.mp (he.symm ▸ mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz) (sub_nonpos.mpr hcoeff))
  exact (areaEnvelope_anti_f hσh hh₁ hz' hf).trans_lt (hMono.trans_lt (second_envelope_at_limit hh hh'))

private theorem second_universal {h b f x w : ℝ}
    (hh : a < h) (hhc : h ≤ c) (hf : 0 < f) (hf₁ : f < 1) (hfb : f ≤ b)
    (hw : 3 * σ ≤ w) (hL : σ ≤ f * (x + w) - x)
    (hN : σ ≤ h * f - f * (x + w) + (1 - h) * x)
    (hA : σ ≤ (1 - h) * (1 - f))
    (hK : h * σ ≤ (h * (1 - x) - w) * (w - σ)) :
    h * x + b * (x + w) - h * b < σ := by
  have hs : 0 < σ := by norm_num
  have hh₀ : 0 < h := (by norm_num : 0 < a).trans hh
  have hh₁ : h < 1 := hhc.trans_lt (by norm_num)
  have hσh : σ < h := (by norm_num : σ < a).trans hh
  let z := w - σ
  have hz : 2 * σ ≤ z := by dsimp [z]; linarith only [hw]
  have hz₀ : 0 < z := (by norm_num : 0 < 2 * σ).trans_le hz
  have eW : z + σ = w := by dsimp [z]; ring
  have hx : x ≤ coordinateEnvelope h z := by
    have ht := (div_le_iff₀ hz₀).2 hK
    have he : h * coordinateEnvelope h z = h - σ - z - h * σ / z := by
      unfold coordinateEnvelope
      field_simp
    have hmul : h * x ≤ h * coordinateEnvelope h z := by
      rw [he]
      change h * σ / z ≤ h * (1 - x) - w at ht
      rw [← eW] at ht
      nlinarith only [ht]
    exact le_of_mul_le_mul_left hmul hh₀
  have hy : x + w < h := by
    have ht := envelope_y_lt hσh hh₁ hz₀
    rw [eW] at ht
    exact (add_le_add_left hx w).trans_lt ht
  by_contra! hOut
  have hFOut : σ ≤ h * x + f * (x + w) - h * f := by
    nlinarith only [hOut, mul_nonneg (sub_nonneg.mpr hfb) (sub_nonneg.mpr hy.le)]
  have hx₀ : 2 * σ ≤ x := by nlinarith only [hFOut, hN]
  have hf₀ : lowerContact h ≤ f := by
    unfold lowerContact
    have hf' : 2 * σ / h ≤ f - x := (div_le_iff₀ hh₀).2 (by nlinarith only [hL, hN])
    calc
      2 * σ + 2 * σ / h ≤ x + (f - x) := add_le_add hx₀ hf'
      _ = f := by ring
  have hfU := le_contactMax hh₁ hA
  have hsmall : h < 17 / 20 := by
    by_contra! hn
    have hfUp : f ≤ 19 / 50 := by
      have hdiv := div_le_div_of_nonneg_left hs.le (sub_pos.mpr hh₁)
        (show 1 - h ≤ 1 - 17 / 20 by linarith only [hn])
      unfold contactMax at hfU
      dsimp [σ] at *
      linarith only [hdiv, hfU]
    have hflo := div_le_div_of_nonneg_left (show 0 ≤ 2 * σ by norm_num) hh₀ hhc
    unfold lowerContact at hf₀
    dsimp [σ, c] at *
    linarith only [hfUp, hflo, hf₀]
  have hT : σ ≤ areaEnvelope h f z := by
    have he : areaEnvelope h f z =
        (h + f) * coordinateEnvelope h z + f * (z + σ) - h * f := by
      unfold areaEnvelope coordinateEnvelope
      field_simp
      ring
    rw [he, eW]
    have ht := mul_le_mul_of_nonneg_left hx (show 0 ≤ h + f by positivity)
    nlinarith only [hFOut, ht]
  rcases le_total h (83 / 100) with hlo | hhi
  · exact (not_le_of_gt (area_first_interval hσh hlo hf₀ hz)) hT
  · have hd : 0 < 1 - h - σ := by dsimp [σ]; linarith only [hsmall]
    have hfU₀ : 0 < contactMax h := hf.trans_le hfU
    have hlow : 3 * σ * (1 - f) ≤ f * z := by
      have he := mul_le_mul_of_nonneg_left hx₀ (sub_nonneg.mpr hf₁.le)
      dsimp [z]
      nlinarith only [hL, he]
    have hlow' : 3 * σ * (1 - contactMax h) ≤ contactMax h * z :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hfU 1) (by positivity)).trans
        (hlow.trans (mul_le_mul_of_nonneg_right hfU hz₀.le))
    have hLim : limitingWidth h ≤ z := by
      apply le_of_mul_le_mul_right _ hfU₀
      have he : limitingWidth h * contactMax h = 3 * σ * (1 - contactMax h) := by
        have clear (s h : ℝ) (hh : 1 - h ≠ 0) (hd : 1 - h - s ≠ 0) :
            (3 * s^2 / (1 - h - s)) * (1 - s / (1 - h)) = 3 * s * (1 - (1 - s / (1 - h))) := by
          field_simp
          ring
        exact clear σ h (sub_pos.mpr hh₁).ne' hd.ne'
      rw [he]
      simpa only [mul_comm (contactMax h)] using hlow'
    exact (not_le_of_gt (second_area_bound hhi hsmall.le hf₀ hLim)) hT

/-- A mixed noncentral point lies in AHB under projection overlap,
independently of the state of the other diagonal half. -/
theorem universal_mixed_noncentral_in_AHB {h b f : ℝ} {P Q : Point}
    (hh : 0 < h) (hh₁ : h < 1) (hhc : h ≤ 89 / 100) (hf : 0 < f) (hf₁ : f < 1) (hfb : f ≤ b)
    (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hm : 93 / 2000 ≤ minTriangleArea (halfSquareConfig h f P Q))
    (hPI : CellI h f P) (hQII : CellII h f Q)
    (hB : 93 / 1000 ≤ |sarea (b, 0) (0, h) P|) :
    InTriangle P (0, 0) (b, 0) (0, h) := by
  have hm' : σ / 2 ≤ minTriangleArea (halfSquareConfig h f P Q) := by dsimp [σ]; linarith only [hm]
  have hs : 0 < σ := by norm_num
  obtain ⟨hlarge, _, hβ⟩ := mixed_half_offsets hh hh₁ hf hf₁ hhc hP hQ hm hPI hQII
  obtain ⟨dH, hcase⟩ := mixed_half_orientations hh hh₁ hf hf₁ hhc hP hQ hm hPI hQII
  obtain ⟨hw, hx, _, hPL, hPK, hPN, _, hHF⟩ :=
    anchor_area_bounds h f σ hh hh₁ hf hf₁ hs P hP (hm'.trans (min_anchor_le h f P Q).1)
  obtain ⟨hv, _, _, _, _, _, _, _⟩ :=
    anchor_area_bounds h f σ hh hh₁ hf hf₁ hs Q hQ (hm'.trans (min_anchor_le h f P Q).2)
  have hL : σ ≤ f * P.2 - P.1 := by
    simpa [lineL, sarea] using ge_of_abs_ge hPL hPI.1.le
  have hN : σ ≤ h * f - f * P.2 + (1 - h) * P.1 := by
    have h := le_neg_of_abs_ge hPN hPI.2.2.le
    unfold lineN sarea at h
    nlinarith only [h]
  have hArea : h * P.1 + b * P.2 - h * b < σ := by
    rcases hcase with ⟨_, hE⟩ | dE
    · exact first_universal hlarge hf hfb (sub_pos.mpr hf₁) hβ.le hL hE
    · obtain ⟨dA, _, _⟩ := pair_I_II_signs h f σ hh hh₁ hf hf₁ hs P Q hP hQ hm' hPI hQII
      have hAa : σ ≤ |sarea P Q (0, 0)| := abs_sarea_ge hm' 4 5 0
      have hHa : σ ≤ |sarea P Q (0, h)| := abs_sarea_ge hm' 4 5 2
      have hEa : σ ≤ |sarea P Q (1, 1)| := abs_sarea_ge hm' 4 5 1
      have hAN := le_neg_of_abs_ge hAa dA.le
      have hEP := ge_of_abs_ge hEa dE.le
      have he : sarea P Q (1, 1) - sarea P Q (0, 0) = (P.2 - P.1) - (Q.2 - Q.1) := by unfold sarea; ring
      have hww : 3 * σ ≤ P.2 - P.1 := by linarith only [hAN, hEP, he, hv]
      have hK := ge_of_abs_ge hPK hPI.2.1.le
      have hh' := (weighted_identity_bounds h σ hs P Q (hs.trans_le hw) hK
        (ge_of_abs_ge hHa dH.le) hEP hv hx).1
      have hD := sub_le_sub_left hv (P.2 - P.1)
      have hProd := hh'.trans (mul_le_mul_of_nonneg_left hD (hs.le.trans hK))
      rw [(lineL_lineK_lineN_eq h f P).2.1] at hProd
      have eW : P.1 + (P.2 - P.1) = P.2 := by ring
      have h := second_universal hlarge hhc hf hf₁ hfb hww (by rwa [eW]) (by rwa [eW]) hHF hProd
      rwa [eW] at h
  have hB' : σ ≤ |h * b - h * P.1 - b * P.2| := by
    rw [← show sarea (b, 0) (0, h) P = h * b - h * P.1 - b * P.2 by unfold sarea; ring]
    exact hB
  have hBpos : 0 < sarea (b, 0) (0, h) P := by
    rw [show sarea (b, 0) (0, h) P = h * b - h * P.1 - b * P.2 by unfold sarea; ring]
    rcases le_abs'.1 hB' with h | h <;> linarith only [h, hArea, hs]
  have hPx := pos_of_mul_pos_right (hs.trans_le hx) hh.le
  have hPy := hPx.trans (sub_pos.mp (hs.trans_le hw))
  refine ⟨?_, hBpos, ?_⟩
  · simpa [sarea] using mul_pos (hf.trans_le hfb) hPy
  · simpa [sarea] using mul_pos hh hPx

end Heilbronn.Ten.OppositeCorners
