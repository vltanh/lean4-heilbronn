module

public import Heilbronn.Ten.Corners.OppositeCornerMixedCross

/-!
# Bounds for the mate and the two triangles

Sections 1 and 4 of `n10/hand/C2_MIXED_CENTRAL.md`. The upper central
mate cannot sit inside AHB, and both triangles along BF are too small
to contain two further points.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

private abbrev σ : ℝ := 93 / 1000
private abbrev a : ℝ := 69 / 100
private abbrev c : ℝ := 89 / 100

private def mateCoordinate (h : ℝ) : ℝ := (h * c - (c + 1) * σ) / (h + c)
private def mateLineFactor (h : ℝ) : ℝ := h - σ * (1 + h) / (h * contactMax h) - σ / c
private def mateLineCeiling (h : ℝ) : ℝ := mateCoordinate h * mateLineFactor h - σ^2 / (h * c)

private theorem ceiling_pos {h : ℝ} (hh : h ≤ c) : 0 < 1 - h - σ := by
  dsimp [c, σ] at *
  linarith only [hh]

private theorem ceiling_eq {h : ℝ} (hh : h < 1) : contactMax h = (1 - h - σ) / (1 - h) := by
  have hne := (sub_pos.mpr hh).ne'
  unfold contactMax
  field_simp

private theorem mateLineCeiling_lt {h : ℝ} (ha : a ≤ h) (hc : h ≤ c) : mateLineCeiling h < σ := by
  have hh₀ : 0 < h := (by norm_num : 0 < a).trans_le ha
  have hh₁ : h < 1 := hc.trans_lt (by norm_num)
  have hden : 0 < 907 - 1000 * h := by dsimp [c] at hc; linarith only [hc]
  have hden' : 0 < 907 - h * 1000 := by linarith only [hden]
  have hsum : 0 < 100 * h + 89 := by positivity
  let N := 890000000 * h^4 - 1251770000 * h^3 + 270351000 * h^2 + 141348747 * h - 8501967
  have he : (σ - mateLineCeiling h) * (10000 * h * (100 * h + 89) * (907 - 1000 * h)) = N := by
    unfold mateLineCeiling mateCoordinate mateLineFactor
    rw [ceiling_eq hh₁]
    have hz : 1 - h - σ ≠ 0 := (ceiling_pos hc).ne'
    have hz' : h + c ≠ 0 := by positivity
    have hz'' : 1 - h ≠ 0 := (sub_pos.mpr hh₁).ne'
    have clear (s c h : ℝ) (hs : h ≠ 0) (hc : c ≠ 0) (hm : h + c ≠ 0)
        (hd : 1 - h - s ≠ 0) (ht : 1 - h ≠ 0) :
        (s - ((h * c - (c + 1) * s) / (h + c) *
          (h - s * (1 + h) / (h * ((1 - h - s) / (1 - h))) - s / c) - s^2 / (h * c))) *
          (h * (h + c) * (1 - h - s) * c) =
        (s * h * (h + c) * (1 - h - s) * c -
          (h * c - (c + 1) * s) *
            (h^2 * (1 - h - s) * c - s * (1 + h) * (1 - h) * c - s * h * (1 - h - s)) +
          s^2 * (h + c) * (1 - h - s)) := by field_simp; ring
    have hcl := clear σ c h hh₀.ne' (by norm_num) hz' hz hz''
    have hscale := congrArg (fun x : ℝ => x * (100000000000 / 89)) hcl
    dsimp [σ, c, N] at *
    convert hscale using 1
    all_goals ring
  let z := h - 4 / 5
  have hz : -11 / 100 ≤ z := by dsimp [z, a] at *; linarith only [ha]
  have hthird := mul_nonneg (sq_nonneg z) (show 0 ≤ z + 11 / 100 by linarith only [hz])
  have hsq := sq_nonneg (z - 6768053 / 1016235400)
  have hpos : 0 < N := by
    dsimp [z, N] at *
    nlinarith only [hthird, hsq, sq_nonneg ((h - 4 / 5)^2)]
  rw [← he] at hpos
  exact sub_pos.mp (pos_of_mul_pos_left hpos (by positivity))

/-- The central mate of the upper noncentral point cannot lie in the
same corner triangle as that point. -/
theorem mixed_mate_corner_false {h b f p u q v : ℝ}
    (ha : 69 / 100 < h) (hh : h ≤ 89 / 100) (hb : 0 < b) (hb₁ : b ≤ 89 / 100)
    (hf : 0 < f) (hq : 0 < q) (hu : 0 ≤ u)
    (hA : 93 / 1000 ≤ (1 - h) * (1 - f)) (hX : 93 / 1000 ≤ h * p)
    (hF : 93 / 1000 ≤ f * u - p) (hQ : 93 / 1000 ≤ v - q)
    (hB : h * q + b * v ≤ h * b - 93 / 1000)
    (hH : 93 / 1000 ≤ h * (q - p) + p * v - q * u) : False := by
  change a < h at ha
  change h ≤ c at hh
  change b ≤ c at hb₁
  change σ ≤ (1 - h) * (1 - f) at hA
  change σ ≤ h * p at hX
  change σ ≤ f * u - p at hF
  change σ ≤ v - q at hQ
  change h * q + b * v ≤ h * b - σ at hB
  change σ ≤ h * (q - p) + p * v - q * u at hH
  have hs : 0 < σ := by norm_num
  have hc : 0 < c := by norm_num
  have h₀ : 0 < h := (by norm_num : 0 < a).trans ha
  have hp := pos_of_mul_pos_right (hs.trans_le hX) h₀.le
  have hf' := le_contactMax (hh.trans_lt (by norm_num)) hA
  have hf₀ := hf.trans_le hf'
  have hvh : 0 ≤ h - v := by
    by_contra! hneg
    nlinarith only [hB, hs, mul_nonneg h₀.le hq.le, mul_pos hb (neg_pos.mpr hneg)]
  have hB' : h * q + c * v ≤ h * c - σ := by
    nlinarith only [hB, mul_nonneg (sub_nonneg.mpr hb₁) hvh]
  have hqR : q ≤ mateCoordinate h := by
    unfold mateCoordinate
    rw [le_div_iff₀ (by positivity : 0 < h + c)]
    have hq' := mul_le_mul_of_nonneg_left hQ hc.le
    nlinarith only [hB', hq']
  have hU : (p + σ) / contactMax h ≤ u := by
    rw [div_le_iff₀ hf₀]
    have h := mul_le_mul_of_nonneg_right hf' hu
    nlinarith only [hF, h]
  have hV : v ≤ h - h / c * q - σ / c := by
    apply le_of_mul_le_mul_right _ hc
    have he : (h - h / c * q - σ / c) * c = h * c - h * q - σ := by
      have expand (h c q s : ℝ) (hc : c ≠ 0) :
          (h - h / c * q - s / c) * c = h * c - h * q - s := by field_simp
      exact expand h c q σ hc.ne'
    rw [he]
    nlinarith only [hB']
  have hp₀ : σ / h ≤ p := (div_le_iff₀ h₀).mpr (by nlinarith only [hX])
  have hline : σ ≤ q * mateLineFactor h - σ^2 / (h * c) := by
    have hV' := mul_le_mul_of_nonneg_left hV hp.le
    have hU' := mul_le_mul_of_nonneg_left hU hq.le
    rw [show (p + σ) / contactMax h = p * (1 / contactMax h) + σ / contactMax h by ring] at hU'
    have he : mateLineFactor h = h - σ / contactMax h -
        (σ / h) * (1 / contactMax h + h / c) := by
      unfold mateLineFactor
      have hfc := hf₀.ne'
      have hhne := h₀.ne'
      generalize contactMax h = t at hfc ⊢
      field_simp
      ring
    have he' : σ^2 / (h * c) = (σ / h) * (σ / c) := by ring
    rw [he, he']
    have hr := mul_le_mul_of_nonneg_right hp₀ (show 0 ≤ q * (1 / contactMax h + h / c) by positivity)
    have hr' := mul_le_mul_of_nonneg_right hp₀ (show 0 ≤ σ / c by positivity)
    calc
      σ ≤ h * (q - p) + p * v - q * u := hH
      _ ≤ h * (q - p) + p * (h - h / c * q - σ / c) -
          q * (p * (1 / contactMax h) + σ / contactMax h) :=
        sub_le_sub (add_le_add_right hV' _) hU'
      _ = q * (h - σ / contactMax h) - p * (q * (1 / contactMax h + h / c)) - p * (σ / c) := by ring
      _ ≤ q * (h - σ / contactMax h) - (σ / h) * (q * (1 / contactMax h + h / c)) -
          (σ / h) * (σ / c) := sub_le_sub (sub_le_sub_left hr _) hr'
      _ = _ := by ring
  have hM : 0 ≤ mateLineFactor h := by
    have hu : 0 < q * mateLineFactor h := by
      have hw : 0 ≤ σ^2 / (h * c) := by positivity
      linarith only [hline, hs, hw]
    exact (pos_of_mul_pos_right hu hq.le).le
  have he : σ ≤ mateLineCeiling h := by
    unfold mateLineCeiling
    exact hline.trans (sub_le_sub_right (mul_le_mul_of_nonneg_right hqR hM) _)
  exact (not_le_of_gt (mateLineCeiling_lt ha.le hh)) he

private def fanCeiling (h : ℝ) : ℝ := c + σ - c * σ * (1 + h) / (h * contactMax h)

private theorem fanCeiling_le {h : ℝ} (ha : a ≤ h) (hc : h ≤ c) :
    fanCeiling h ≤ 1116359 / 1610000 := by
  have hh : 0 < h := (by norm_num : 0 < a).trans_le ha
  have h₁ : h < 1 := hc.trans_lt (by norm_num)
  have hh₀ : 0 < 1 - h - σ := ceiling_pos hc
  have hden : 0 < 907 - 1000 * h := by dsimp [c] at hc; linarith only [hc]
  have he : ((1116359 / 1610000 : ℝ) - fanCeiling h) * (h * (1 - h - σ)) =
      2759 * (100 * h - 69) * (1207 * h - 700) / 1610000000 := by
    unfold fanCeiling
    rw [ceiling_eq h₁]
    have clear (c s h M : ℝ) (hh : h ≠ 0) (hd : 1 - h - s ≠ 0) (h₁ : 1 - h ≠ 0) :
        (M - (c + s - c * s * (1 + h) / (h * ((1 - h - s) / (1 - h))))) *
          (h * (1 - h - s)) =
        (M - c - s) * (h * (1 - h - s)) + c * s * (1 + h) * (1 - h) := by field_simp; ring
    rw [clear c σ h _ hh.ne' hh₀.ne' (sub_pos.mpr h₁).ne']
    dsimp [σ, c]
    ring
  have hu : 0 ≤ 100 * h - 69 := by dsimp [a] at ha; linarith only [ha]
  have hv : 0 ≤ 1207 * h - 700 := by dsimp [a] at ha; linarith only [ha]
  have hpos : 0 ≤ (2759 : ℝ) * (100 * h - 69) * (1207 * h - 700) / 1610000000 := by positivity
  rw [← he] at hpos
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right (mul_pos hh hh₀)).mp hpos)

/-- The noncentral point makes the second triangle along BF too small to
contain two further points. -/
theorem mixed_fan_area_lt {h b f x y : ℝ} (hh : 69 / 100 ≤ h) (hh₁ : h ≤ 89 / 100)
    (hbf : f ≤ b) (hb₁ : b ≤ 89 / 100) (hf : 0 < f) (hy : y ≤ 1)
    (hA : 93 / 1000 ≤ (1 - h) * (1 - f)) (hX : 93 / 1000 ≤ h * x)
    (hF : 93 / 1000 ≤ f * y - x) :
    b - x - (b - f) * y < 34689 / 50000 := by
  change a ≤ h at hh
  change h ≤ c at hh₁
  change b ≤ c at hb₁
  change σ ≤ (1 - h) * (1 - f) at hA
  change σ ≤ h * x at hX
  change σ ≤ f * y - x at hF
  have h₀ : 0 < h := (by norm_num : 0 < a).trans_le hh
  have hc : 0 < c := by norm_num
  have hs : 0 < σ := by norm_num
  have hf' : f ≤ contactMax h := le_contactMax (hh₁.trans_lt (by norm_num)) hA
  have hy' : (x + σ) / f ≤ y := (div_le_iff₀ hf).mpr (by nlinarith only [hF])
  have hx := (div_le_iff₀ h₀).mpr (show σ ≤ x * h by nlinarith only [hX])
  have h₁ : b - x - (b - f) * y ≤ c - x - (c - f) * y := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb₁) (sub_nonneg.mpr hy)]
  have h₂ : c - x - (c - f) * y ≤ c + σ - c / f * (x + σ) := by
    have hp := mul_le_mul_of_nonneg_left hy' (sub_nonneg.mpr (hbf.trans hb₁))
    have e : (c - f) * ((x + σ) / f) = c / f * (x + σ) - (x + σ) := by
      have expand (c f x s : ℝ) (hf : f ≠ 0) :
          (c - f) * ((x + s) / f) = c / f * (x + s) - (x + s) := by field_simp
      exact expand c f x σ hf.ne'
    rw [e] at hp
    linarith only [hp]
  have h₃ : c + σ - c / f * (x + σ) ≤ c + σ - c * σ * (1 + h) / (h * f) := by
    have hp := mul_le_mul_of_nonneg_left (add_le_add_left hx σ) (show 0 ≤ c / f by positivity)
    have e : c / f * (σ / h + σ) = c * σ * (1 + h) / (h * f) := by field_simp
    rw [e] at hp
    exact sub_le_sub_left hp _
  have h₄ : c + σ - c * σ * (1 + h) / (h * f) ≤ fanCeiling h := by
    unfold fanCeiling
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) (mul_pos h₀ hf)
      (mul_le_mul_of_nonneg_left hf' h₀.le)) _
  exact (h₁.trans (h₂.trans (h₃.trans (h₄.trans (fanCeiling_le hh hh₁))))).trans_lt (by norm_num)

end Heilbronn.Ten.OppositeCorners
