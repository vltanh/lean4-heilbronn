module

public import Heilbronn.Ten.Corners.OppositeCornerMixedSame

/-!
# A mixed cross pair cannot share the noncentral corner

The coordinate bounds of `n10/hand/C2_MIXED_CROSS.md`. The H sign
is forced by the first quadratic bound. Positive H and B signs inside
the corner give incompatible bounds on the lower point's x-coordinate.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

private abbrev σ : ℝ := 93 / 1000
private abbrev a : ℝ := 69 / 100
private abbrev c : ℝ := 89 / 100
private abbrev r : ℝ := 11 / 100
private abbrev H₀ : ℝ := 17 / 20

/-- The anchor area yields this upper bound for the top contact. -/
def contactMax (h : ℝ) : ℝ := 1 - (93 / 1000) / (1 - h)

/-- The top contact is bounded by the ceiling forced by the opposite anchor area. -/
theorem le_contactMax {h f : ℝ} (hh : h < 1) (hf : 93 / 1000 ≤ (1 - h) * (1 - f)) :
    f ≤ contactMax h := by
  change σ ≤ (1 - h) * (1 - f) at hf
  have hb : σ / (1 - h) ≤ 1 - f :=
    (div_le_iff₀ (sub_pos.mpr hh)).mpr (by nlinarith only [hf])
  change f ≤ 1 - σ / (1 - h)
  linarith only [hb]

private theorem mixed_cross_x_bound {h b f x y T : ℝ} (hh : 0 < h) (hh₁ : h < 1)
    (hb : 0 < b) (hbc : b ≤ c) (hf : 0 < f) (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hA : σ ≤ (1 - h) * (1 - f)) (hF : σ ≤ f * y - x)
    (hC : h * x + b * y ≤ h * b - σ)
    (hT : (T * (c + contactMax h * h) -
      (contactMax h * h * c - contactMax h * σ - c * σ)) * (1 - h) > 0) :
    x < T := by
  have hs : 0 < σ := by norm_num
  have hf₀ := le_contactMax hh₁ hA
  have hf₁ := hf.trans_le hf₀
  have hhy : 0 ≤ h - y := by
    by_contra! h
    nlinarith only [hC, hs, mul_pos hb (neg_pos.mpr h), mul_nonneg hh.le hx]
  have hCC : h * x + c * y ≤ h * c - σ := by
    nlinarith only [hC, mul_nonneg (sub_nonneg.mpr hbc) hhy]
  have hFF : σ + x ≤ contactMax h * y := by
    have hw := mul_le_mul_of_nonneg_right hf₀ hy
    linarith only [hF, hw]
  have hbound : x * (c + contactMax h * h) ≤
      contactMax h * h * c - contactMax h * σ - c * σ := by
    nlinarith only [mul_le_mul_of_nonneg_left hFF (show 0 ≤ c by norm_num),
      mul_le_mul_of_nonneg_left hCC hf₁.le]
  have hT' := pos_of_mul_pos_left hT (sub_nonneg.mpr hh₁.le)
  have hnew := hbound.trans_lt (sub_pos.mp hT')
  exact lt_of_mul_lt_mul_right hnew (show 0 ≤ c + contactMax h * h by positivity)

private theorem below_x_max_first {h : ℝ} (hh : h ≤ 41 / 50) :
    ((21 / 100 : ℝ) * (c + contactMax h * h) -
      (contactMax h * h * c - contactMax h * σ - c * σ)) * (1 - h) > 0 := by
  have h₁ : 1 - h ≠ 0 := by linarith only [hh]
  have he : ((21 / 100 : ℝ) * (c + contactMax h * h) -
      (contactMax h * h * c - contactMax h * σ - c * σ)) * (1 - h) =
      (680000 * h^2 - 979430 * h + 354021) / 1000000 := by
    dsimp [contactMax, c, σ]
    field_simp
    ring
  rw [he]
  nlinarith only [sq_nonneg (h - 97943 / 136000)]

private theorem below_x_max_second {h : ℝ} (hh : 41 / 50 ≤ h) (hc : h ≤ c) :
    ((7 / 40 : ℝ) * (c + contactMax h * h) -
      (contactMax h * h * c - contactMax h * σ - c * σ)) * (1 - h) > 0 := by
  have h₁ : 1 - h ≠ 0 := by dsimp [c] at hc; linarith only [hc]
  have he : ((7 / 40 : ℝ) * (c + contactMax h * h) -
      (contactMax h * h * c - contactMax h * σ - c * σ)) * (1 - h) =
      (715000 * h^2 - 980025 * h + 322871) / 1000000 := by
    dsimp [contactMax, c, σ]
    field_simp
    ring
  rw [he]
  have hb := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 715000 * (h + 41 / 50) - 980025 by
    linarith only [hh])
  nlinarith only [hb]

private theorem mixed_cross_quadratic {h b z L K Z : ℝ}
    (hh₀ : a ≤ h) (hb : 0 < b) (hbc : b ≤ c) (hz : 0 ≤ z) (hzZ : z ≤ Z)
    (hL : h - σ - σ / c ≤ L) (hK : K ≤ h / c + r)
    (hMono : 0 ≤ L - 2 * K * Z) (hK₀ : 0 ≤ K)
    (hMax : Z * (L - K * Z) < σ) :
    z * (h - σ - σ / b - (h / b + r) * z) < σ := by
  have hsdiv := div_le_div_of_nonneg_left (show 0 ≤ σ by norm_num) hb hbc
  have hhdiv := div_le_div_of_nonneg_left (show 0 ≤ h from (by norm_num : 0 ≤ a).trans hh₀) hb hbc
  have hL' : h - σ - σ / b ≤ L := (sub_le_sub_left hsdiv _).trans hL
  have hK' : K ≤ h / b + r := hK.trans (add_le_add_left hhdiv _)
  have hsmall : z * (h - σ - σ / b - (h / b + r) * z) ≤ z * (L - K * z) :=
    mul_le_mul_of_nonneg_left (sub_le_sub hL' (mul_le_mul_of_nonneg_right hK' hz)) hz
  have hmon : 0 ≤ L - K * (z + Z) := by
    have hProd := mul_le_mul_of_nonneg_left hzZ hK₀
    nlinarith only [hMono, hProd]
  have hlarge : z * (L - K * z) ≤ Z * (L - K * Z) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hzZ) hmon]
  exact hsmall.trans_lt (hlarge.trans_lt hMax)

/-- The H sign of an upper cell-I point and a lower central point is
positive whenever the upper point lies in the A corner triangle. -/
theorem mixed_cross_H_pos {h b f d x y u v : ℝ}
    (ha : 69 / 100 < h) (hh : h ≤ 89 / 100) (hb : 0 < b) (hbc : b ≤ 89 / 100)
    (hf : 0 < f) (hd : 11 / 100 ≤ d) (hx : 0 < x) (hy : 0 ≤ y) (hu : 0 < u)
    (hA : 93 / 1000 ≤ (1 - h) * (1 - f)) (hF : 93 / 1000 ≤ f * y - x)
    (hC : h * x + b * y ≤ h * b - 93 / 1000)
    (hD : 93 / 1000 ≤ v - d * u) (hY : 93 / 1000 ≤ y * u - x * v)
    (hH : 93 / 1000 ≤ |h * (u - x) - (y * u - x * v)|) :
    0 < h * (u - x) - (y * u - x * v) := by
  change a < h at ha
  change h ≤ c at hh
  change b ≤ c at hbc
  change r ≤ d at hd
  change σ ≤ (1 - h) * (1 - f) at hA
  change σ ≤ f * y - x at hF
  change h * x + b * y ≤ h * b - σ at hC
  change σ ≤ v - d * u at hD
  change σ ≤ y * u - x * v at hY
  change σ ≤ |h * (u - x) - (y * u - x * v)| at hH
  have h₀ : 0 < h := (by norm_num : 0 < a).trans ha
  have h₁ : h < 1 := hh.trans_lt (by norm_num)
  have hV : σ + r * u ≤ v := by
    linarith only [hD, mul_le_mul_of_nonneg_right hd hu.le]
  have hYC : y ≤ h - h / b * x - σ / b := by
    have he : (h - h / b * x - σ / b) * b = h * b - h * x - σ := by field_simp
    exact le_of_mul_le_mul_right (by rw [he]; linarith only [hC]) hb
  rcases le_abs'.1 hH with hn | hp
  · exfalso
    let z := min x u
    have hz : 0 ≤ z := le_min hx.le hu.le
    have hzx : z ≤ x := min_le_left _ _
    have hq : σ ≤ z * (h - σ - σ / b - (h / b + r) * z) := by
      have hK : 0 ≤ h / b + r := by positivity
      rcases le_total x u with hxu | hux
      · dsimp only [z]
        rw [min_eq_left hxu]
        have h₁ := mul_le_mul_of_nonneg_left hYC hu.le
        have h₂ := mul_le_mul_of_nonneg_left hV hx.le
        have h₃ := mul_le_mul_of_nonneg_right hxu (show 0 ≤ x * (h / b + r) + σ / b by positivity)
        dsimp [σ, r] at *
        nlinarith only [hn, h₁, h₂, h₃]
      · dsimp only [z]
        rw [min_eq_right hux]
        have h₁ := mul_le_mul_of_nonneg_left hYC hu.le
        have h₂ := mul_le_mul_of_nonneg_left hV hx.le
        have h₃ := mul_le_mul_of_nonneg_right hux (show 0 ≤ u * (h / b + r) + σ by positivity)
        dsimp [σ, r] at *
        nlinarith only [hY, h₁, h₂, h₃]
    rcases le_total h (41 / 50) with hlo | hhi
    · have hxcap := mixed_cross_x_bound h₀ h₁ hb hbc hf hy hx.le hA hF hC (below_x_max_first hlo)
      have hL : h - σ - σ / c ≤ 41 / 50 - σ - σ / c := by linarith only [hlo]
      have hK : a / c + r ≤ h / c + r :=
        add_le_add_left (div_le_div_of_nonneg_right ha.le (by norm_num : 0 ≤ c)) _
      exact (not_le_of_gt (mixed_cross_quadratic ha.le hb hbc hz (hzx.trans hxcap.le) hL hK
        (by norm_num) (by norm_num) (by norm_num))).elim hq
    · have hxcap := mixed_cross_x_bound h₀ h₁ hb hbc hf hy hx.le hA hF hC (below_x_max_second hhi hh)
      have hL : h - σ - σ / c ≤ c - σ - σ / c := sub_le_sub_right (sub_le_sub_right hh σ) (σ / c)
      have hK : (41 / 50) / c + r ≤ h / c + r :=
        add_le_add_left (div_le_div_of_nonneg_right hhi (by norm_num : 0 ≤ c)) _
      exact (not_le_of_gt (mixed_cross_quadratic ha.le hb hbc hz (hzx.trans hxcap.le) hL hK
        (by norm_num) (by norm_num) (by norm_num))).elim hq
  · exact (by norm_num : 0 < σ).trans_le hp

private def crossHeight (h u : ℝ) : ℝ := h * (1 - u / c) - σ / (u - σ / h)

private theorem crossHeight_mono {h h' u : ℝ} (hh : 0 < h) (hh' : h ≤ h')
    (hu : u ≤ c) (hu' : σ / h < u) : crossHeight h u ≤ crossHeight h' u := by
  have hDiv := div_le_div_of_nonneg_left (show 0 ≤ σ by norm_num) hh hh'
  have hPos : 0 < u - σ / h := sub_pos.mpr hu'
  have hSub := sub_le_sub_left hDiv u
  have hu₀ : u / c ≤ 1 := (div_le_iff₀ (by norm_num : 0 < c)).mpr (by simpa using hu)
  have hFirst := mul_le_mul_of_nonneg_right hh' (sub_nonneg.mpr hu₀)
  have hSecond := div_le_div_of_nonneg_left (show 0 ≤ σ by norm_num) hPos hSub
  exact sub_le_sub hFirst hSecond

private theorem crossHeight_implies_large_h {h u : ℝ} (hh : 0 < h) (hu : u ≤ c)
    (hu' : σ / h < u) (hV : σ / (1 - u) ≤ crossHeight h u) : H₀ < h := by
  by_contra! hn
  have hU : u < 1 := hu.trans_lt (by norm_num)
  have hU₀ : σ / H₀ < u := (div_le_div_of_nonneg_left (show 0 ≤ σ by norm_num) hh hn).trans_lt hu'
  have h₁ : 0 < u - σ / H₀ := sub_pos.mpr hU₀
  have h₂ : 0 < 1 - u := sub_pos.mpr hU
  have hCap := hV.trans (crossHeight_mono hh hn hu hu')
  let z := u - 39 / 100
  have he : (crossHeight H₀ u - σ / (1 - u)) * ((u - σ / H₀) * (1 - u)) =
      (85 / 89) * z^3 - (141 / 178) * z^2 - (1097 / 178000) * z - 165153 / 151300000 := by
    have clear (s h t v : ℝ) (hv : v - t ≠ 0) (hv' : 1 - v ≠ 0) :
        (h * (1 - v / c) - s / (v - t) - s / (1 - v)) * ((v - t) * (1 - v)) =
          h * (1 - v / c) * ((v - t) * (1 - v)) - s * (1 - v) - s * (v - t) := by
      field_simp
    unfold crossHeight
    rw [clear σ H₀ (σ / H₀) u h₁.ne' h₂.ne']
    dsimp [z, H₀, σ, c]
    ring
  have hnon := mul_nonneg (sub_nonneg.mpr hCap) (mul_nonneg h₁.le h₂.le)
  rw [he] at hnon
  have hz : z ≤ 61 / 100 := by dsimp [z]; linarith only [hU]
  have h₃ := mul_le_mul_of_nonneg_right hz (sq_nonneg z)
  have hsq := sq_nonneg (z + 1097 / 74600)
  nlinarith only [hnon, h₃, hsq]

private theorem crossHeight_implies_small_u {h u : ℝ} (hh : 0 < h) (hh₁ : h ≤ c) (hu : u ≤ c)
    (hu' : σ / h < u) (hV : σ / (1 - u) ≤ crossHeight h u) : u < 1 / 2 := by
  by_contra! hn
  have hCap := hV.trans (crossHeight_mono hh hh₁ hu hu')
  have hu₁ : u < 1 := hu.trans_lt (by norm_num)
  have hd : 0 < u - σ / c := by
    have h := div_le_div_of_nonneg_left (show 0 ≤ σ by norm_num) hh hh₁
    exact sub_pos.mpr (h.trans_lt hu')
  have hhalf : 0 < (1 / 2 : ℝ) - σ / c := by norm_num
  have hnum : σ ≤ ((1 / 2 : ℝ) - σ / c)^2 := by norm_num
  have hden : σ ≤ (1 / 2 - σ / c) * (u - σ / c) := hnum.trans (by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hn _) hhalf.le)
  have hdiff : σ / (1 / 2 - σ / c) - σ / (u - σ / c) ≤ u - 1 / 2 := by
    have he : σ / (1 / 2 - σ / c) - σ / (u - σ / c) =
        σ * (u - 1 / 2) / ((1 / 2 - σ / c) * (u - σ / c)) := by
      have expand (s p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
          s / p - s / q = s * (q - p) / (p * q) := by field_simp
      rw [expand σ _ _ hhalf.ne' hd.ne']
      ring
    rw [he, div_le_iff₀ (mul_pos hhalf hd)]
    nlinarith only [mul_le_mul_of_nonneg_right hden (sub_nonneg.mpr hn)]
  have hlow := div_le_div_of_nonneg_left (show 0 ≤ σ by norm_num) (sub_pos.mpr hu₁)
    (sub_le_sub_left hn 1)
  unfold crossHeight at hCap
  dsimp [σ, c] at *
  nlinarith only [hCap, hdiff, hlow]

private def crossSlope (h : ℝ) : ℝ := h^2 / σ - (1 + h) / contactMax h - h / c

private theorem crossSlope_le {h : ℝ} (hh : H₀ ≤ h) (hc : h ≤ c) :
    crossSlope h ≤ 305930 / 157263 := by
  have hden : 0 < 1 - h - σ := by dsimp [c, σ] at *; linarith only [hc]
  have hden₀ : 0 < 1 - H₀ - σ := by norm_num
  have hratio (t : ℝ) (ht : 0 < 1 - t - σ) :
      (1 + t) / contactMax t = 1 + t - σ + σ * (2 - σ) / (1 - t - σ) := by
    have ht' : 0 < 1 - t := by dsimp [σ] at *; linarith only [ht]
    have he : contactMax t = (1 - t - σ) / (1 - t) := by
      unfold contactMax
      field_simp
    rw [he]
    have expand (s t : ℝ) (ht : 1 - t ≠ 0) (ht' : 1 - t - s ≠ 0) :
        (1 + t) / ((1 - t - s) / (1 - t)) =
          1 + t - s + s * (2 - s) / (1 - t - s) := by field_simp; ring
    exact expand σ t ht'.ne' ht.ne'
  have he : crossSlope h - crossSlope H₀ =
      (h - H₀) * ((h + H₀) / σ - 1 - 1 / c -
        σ * (2 - σ) / ((1 - h - σ) * (1 - H₀ - σ))) := by
    unfold crossSlope
    rw [hratio h hden, hratio H₀ hden₀]
    have expand (s c h t : ℝ) (hs : s ≠ 0) (hc : c ≠ 0)
        (hh : 1 - h - s ≠ 0) (ht : 1 - t - s ≠ 0) :
        (h^2 / s - (1 + h - s + s * (2 - s) / (1 - h - s)) - h / c) -
          (t^2 / s - (1 + t - s + s * (2 - s) / (1 - t - s)) - t / c) =
          (h - t) * ((h + t) / s - 1 - 1 / c - s * (2 - s) / ((1 - h - s) * (1 - t - s))) := by
      field_simp
      ring
    exact expand σ c h H₀ (by norm_num) (by norm_num) hden.ne' hden₀.ne'
  have hdenle : (1 - h - σ) * (1 - H₀ - σ) ≤ (1 - H₀ - σ)^2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith only [hh]) hden₀.le
  have hDiv := div_le_div_of_nonneg_left (show 0 ≤ σ * (2 - σ) by norm_num)
    (mul_pos hden hden₀) hdenle
  have hsum := div_le_div_of_nonneg_right (show h + H₀ ≤ 2 * c by
    have hh₀ : H₀ ≤ c := by norm_num
    linarith only [hc, hh₀]) (show 0 ≤ σ by norm_num)
  have hfac : (h + H₀) / σ - 1 - 1 / c -
      σ * (2 - σ) / ((1 - h - σ) * (1 - H₀ - σ)) ≤ 0 := by
    norm_num [H₀, σ, c] at hsum hDiv ⊢
    linarith only [hsum, hDiv]
  have hm := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) hfac
  have hval : crossSlope H₀ = 305930 / 157263 := by norm_num [crossSlope, contactMax, H₀, σ, c]
  linarith only [he, hm, hval]

/-- The two positive corner-line signs for a mixed cross pair are
incompatible with the lower point's central clearances. -/
theorem mixed_cross_inside_cut_false {h b f d x y u v : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 89 / 100) (hb : 0 < b) (hb₁ : b ≤ 89 / 100)
    (hf : 0 < f) (hu : 0 < u) (hub : u < b) (hvh : v < h)
    (hA : 93 / 1000 ≤ (1 - h) * (1 - f)) (hX : 93 / 1000 ≤ h * x)
    (hF : 93 / 1000 ≤ f * y - x)
    (hD : 93 / 1000 ≤ v - d * u) (hK : 93 / 1000 ≤ b * d - d * u + (1 - b) * v)
    (hC : 93 / 1000 ≤ h * b - h * u - b * v)
    (hH : 93 / 1000 ≤ h * (u - x) - (y * u - x * v))
    (hB : 93 / 1000 ≤ b * (y - v) - (y * u - x * v)) : False := by
  change h ≤ c at hh₁
  change b ≤ c at hb₁
  change σ ≤ (1 - h) * (1 - f) at hA
  change σ ≤ h * x at hX
  change σ ≤ f * y - x at hF
  change σ ≤ v - d * u at hD
  change σ ≤ b * d - d * u + (1 - b) * v at hK
  change σ ≤ h * b - h * u - b * v at hC
  change σ ≤ h * (u - x) - (y * u - x * v) at hH
  change σ ≤ b * (y - v) - (y * u - x * v) at hB
  have hs : 0 < σ := by norm_num
  have hh' : h < 1 := hh₁.trans_lt (by norm_num)
  have huc : u ≤ c := hub.le.trans hb₁
  have hu₁ : u < 1 := huc.trans_lt (by norm_num)
  have hLow : σ / (1 - u) ≤ v := by
    have hlam := mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hub.le)
    have hlam' := mul_le_mul_of_nonneg_left hK hu.le
    have hres : b * σ ≤ b * (v * (1 - u)) := by nlinarith only [hlam, hlam']
    rw [div_le_iff₀ (sub_pos.mpr hu₁)]
    exact le_of_mul_le_mul_left hres hb
  have hPair : b * σ ≤ (u - x) * (h * (b - u) - b * v) := by
    nlinarith only [mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr hub.le),
      mul_le_mul_of_nonneg_left hB hu.le]
  have hw : 0 < h * (b - u) - b * v := by nlinarith only [hs, hC]
  have hux := pos_of_mul_pos_left ((mul_pos hb hs).trans_le hPair) hw.le
  have hx : σ / h ≤ x := (div_le_iff₀ hh).mpr (by nlinarith only [hX])
  let z := u - σ / h
  have hz : 0 < z := sub_pos.mpr (hx.trans_lt (sub_pos.mp hux))
  have hMul : b * σ ≤ z * (h * (b - u) - b * v) :=
    hPair.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hx u) hw.le)
  have hV : v ≤ crossHeight h u := by
    unfold crossHeight
    have hd := (div_le_iff₀ hz).mpr (le_of_mul_le_mul_left
      (show b * σ ≤ b * ((h * (1 - u / b) - v) * z) by
        have he : b * ((h * (1 - u / b) - v) * z) = z * (h * (b - u) - b * v) := by field_simp
        rwa [he]) hb)
    have h := div_le_div_of_nonneg_left hu.le hb hb₁
    have hw := mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) hh.le
    linarith only [hd, hw]
  have hBoth := hLow.trans hV
  have hLarge := crossHeight_implies_large_h hh huc (sub_pos.mp hz) hBoth
  have hSmall := crossHeight_implies_small_u hh hh₁ huc (sub_pos.mp hz) hBoth
  have hf₀ := le_contactMax hh' hA
  have hy : (x + σ) / f ≤ y := (div_le_iff₀ hf).2 (by nlinarith only [hF])
  have hCoef : 0 ≤ h - v + u / f := add_nonneg (sub_nonneg.mpr hvh.le) (by positivity)
  have hR : σ ≤ h * u - (σ / h) * (h - v + u / f) - σ * u / f := by
    have hY := mul_le_mul_of_nonneg_right hy hu.le
    rw [show (x + σ) / f * u = x * (u / f) + σ * (u / f) by ring] at hY
    have he : h * (u - x) - (y * u - x * v) = h * (u - x) + x * v - y * u := by ring
    have hbound := (hH.trans_eq he).trans (sub_le_sub_left hY _)
    have he' : h * (u - x) + x * v - (x * (u / f) + σ * (u / f)) =
        h * u - x * (h - v + u / f) - σ * (u / f) := by ring
    rw [he'] at hbound
    rw [show σ * u / f = σ * (u / f) by ring]
    exact hbound.trans (sub_le_sub_right (sub_le_sub_left (mul_le_mul_of_nonneg_right hx hCoef) _) _)
  have hLin : 2 * h - u * (h^2 / σ - (1 + h) / f) ≤ v := by
    have hscaled := mul_le_mul_of_nonneg_left hR (show 0 ≤ h / σ by positivity)
    have he : (h / σ) * (h * u - (σ / h) * (h - v + u / f) - σ * u / f) =
        u * (h^2 / σ - (1 + h) / f) + v - h := by field_simp; ring
    have he' : h / σ * σ = h := by field_simp
    rw [he, he'] at hscaled
    linarith only [hscaled]
  have hFrac := div_le_div_of_nonneg_left (show 0 ≤ 1 + h by positivity) hf hf₀
  have hLin' : 2 * h - u * (h^2 / σ - (1 + h) / contactMax h) ≤ v := by
    have hw := mul_le_mul_of_nonneg_left (sub_le_sub_left hFrac (h^2 / σ)) hu.le
    exact (sub_le_sub_left hw (2 * h)).trans hLin
  have hU : h ≤ crossSlope h * z := by
    have hZ : σ / z ≤ u * crossSlope h - h := by
      unfold crossHeight at hV
      unfold crossSlope
      nlinarith only [hV, hLin']
    have hM := (div_le_iff₀ hz).1 hZ
    have he : h * z + σ = h * u := by dsimp [z]; field_simp; ring
    have hchain : u * h ≤ u * (crossSlope h * z) := by nlinarith only [he, hM]
    exact le_of_mul_le_mul_left hchain hu
  have hSmax := crossSlope_le hLarge.le hh₁
  have hdiff := mul_le_mul_of_nonneg_right hSmax hz.le
  have hZ : H₀ / (305930 / 157263) ≤ z :=
    (div_le_iff₀ (by norm_num)).2 (by simpa only [mul_comm] using hLarge.le.trans (hU.trans hdiff))
  have hD := div_le_div_of_nonneg_left hs.le hh hh₁
  dsimp [z, H₀, σ, c] at *
  linarith only [hZ, hD, hSmall]

end Heilbronn.Ten.OppositeCorners
