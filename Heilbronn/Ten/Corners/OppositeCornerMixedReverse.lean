module

public import Heilbronn.Ten.Corners.OppositeCornerMixedContainment

/-!
# The reverse BF orientation for opposite mixed halves

The necessary scalar inequalities in `n10/hand/C2_OPPOSITE_REVERSE.md`
are incompatible on the full contact interval. The coordinate
argument obtains one inequality from each of the two fan containments.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

private abbrev σ : ℝ := 93 / 1000
private abbrev c : ℝ := 89 / 100
private abbrev a : ℝ := 93 / 890
private abbrev A₀ : ℝ := 17577 / 89000

/-- The contact polynomial forced by a reverse-BF fan containment. -/
def reverseContactPolynomial (f b : ℝ) : ℝ :=
  (f * (b + 93 / 1000) - b * (17577 / 89000)) * (b - 2 * (93 / 1000)) -
    (93 / 1000) * (1 + b - f) * (f + 17577 / 89000)

/-- A lower central point in the reverse-BF fan of an upper noncentral
point forces positivity of the contact polynomial. -/
theorem reverse_contact_nonneg {h f b x y u z : ℝ}
    (hh : 0 < h) (hhc : h ≤ 89 / 100) (hf : 3 / 10 < f) (hfb : f ≤ b)
    (hy : 0 ≤ y) (hy₁ : y ≤ 1)
    (hX : 93 / 1000 ≤ h * x) (hY : 93 / 1000 ≤ f * y - x)
    (hD : 93 / 1000 ≤ u - z) (hR : 93 / 1000 ≤ b - u - (b - f) * z)
    (hFan : 93 / 1000 ≤ (b - x - (b - f) * y) * z - y * (b - u - (b - f) * z)) :
    0 ≤ reverseContactPolynomial f b := by
  change h ≤ c at hhc
  change σ ≤ h * x at hX
  change σ ≤ f * y - x at hY
  change σ ≤ u - z at hD
  change σ ≤ b - u - (b - f) * z at hR
  change σ ≤ (b - x - (b - f) * y) * z - y * (b - u - (b - f) * z) at hFan
  let v := b - f
  let p := b - x - v * y
  have bv : 0 ≤ v := sub_nonneg.mpr hfb
  have hf₀ : 0 < f := (by norm_num : 0 < (3 / 10 : ℝ)).trans hf
  have hb := hf₀.trans_le hfb
  have hs : 0 < σ := by norm_num
  have hp : σ ≤ p := by
    dsimp [p, v]
    nlinarith only [hY, mul_nonneg hb.le (sub_nonneg.mpr hy₁)]
  have hz : (1 + v) * z ≤ b - 2 * σ := by dsimp [v]; nlinarith only [hR, hD]
  have hbound : σ * (1 + y) ≤ p * z := by
    have hr := mul_le_mul_of_nonneg_left hR hy
    dsimp [p, v]
    nlinarith only [hFan, hr]
  have hlim := mul_le_mul_of_nonneg_left hz (hs.le.trans hp)
  have hlim' := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 1 + v by positivity)
  have hf₂ : 0 ≤ b - 2 * σ := by have hf' := hf.trans_le hfb; dsimp [σ]; linarith only [hf']
  have hx : a ≤ x := by
    have hp := (div_le_iff₀ hh).2 (show σ ≤ x * h by nlinarith only [hX])
    have hm := div_le_div_of_nonneg_left hs.le hh hhc
    have he : σ / c = a := by norm_num
    rw [he] at hm
    exact hm.trans hp
  have hY' : A₀ / f ≤ y := by
    rw [div_le_iff₀ hf₀]
    dsimp [A₀, a, σ] at *
    linarith only [hx, hY]
  have hnecessary : 0 ≤ (b - a - v * (A₀ / f)) * (b - 2 * σ) - σ * (1 + v) * (1 + A₀ / f) := by
    have hx' := mul_le_mul_of_nonneg_right hx hf₂
    have hy' := mul_le_mul_of_nonneg_right hY' (show 0 ≤ v * (b - 2 * σ) + σ * (1 + v) by positivity)
    let base := b * (b - 2 * σ) - σ * (1 + v)
    let coef := v * (b - 2 * σ) + σ * (1 + v)
    have hbound : 0 ≤ base - x * (b - 2 * σ) - y * coef := by
      dsimp only [base, coef, p] at *
      nlinarith only [hlim, hlim']
    calc
      0 ≤ base - x * (b - 2 * σ) - y * coef := hbound
      _ ≤ base - a * (b - 2 * σ) - (A₀ / f) * coef :=
        sub_le_sub (sub_le_sub_left hx' _) hy'
      _ = _ := by dsimp only [base, coef]; ring
  have he : f * ((b - a - v * (A₀ / f)) * (b - 2 * σ) - σ * (1 + v) * (1 + A₀ / f)) =
      reverseContactPolynomial f b := by
    unfold reverseContactPolynomial
    dsimp [a, A₀, v, σ]
    field_simp
    ring
  exact he ▸ mul_nonneg hf₀.le hnecessary

private def reverseCubic (v : ℝ) : ℝ := 11125000 * v^3 + 9311500 * v^2 - 3106261 * v + 246761

private theorem reverseCubic_pos {v : ℝ} (hv : 0 ≤ v) : 0 < reverseCubic v := by
  let z := v - 2 / 15
  have hz : -2 / 15 ≤ z := by dsimp [z]; linarith only [hv]
  have h₃ := mul_nonneg (sq_nonneg z) (show 0 ≤ z + 2 / 15 by linarith only [hz])
  have hsq := sq_nonneg (z - 89583 / 73669000)
  unfold reverseCubic
  dsimp [z] at *
  nlinarith only [h₃, hsq]

/-- The two reverse-BF fan inequalities are incompatible under
projection overlap and the mixed contact bounds. -/
theorem reverse_contact_impossible {f b : ℝ}
    (hf : 3 / 10 < f) (hfb : f ≤ b) (hb : b < 7 / 10)
    (hF : 0 ≤ reverseContactPolynomial f b) (hF' : 0 ≤ reverseContactPolynomial (1 - b) (1 - f)) :
    False := by
  let v := b - f
  let r := f + b - 1
  let C := (11125000 * v + 26911500) / 44500000
  let J := (55625 * r^2 - 55625 * v^2 + 46615 * v + 85872) / 222500
  have hv : 0 ≤ v := sub_nonneg.mpr hfb
  have hv₁ : v < 2 / 5 := by dsimp [v]; linarith only [hb, hf]
  have hr : |r| < 2 / 5 := by
    apply abs_lt.mpr
    dsimp [r]
    constructor <;> linarith only [hf, hfb, hb]
  have eS : reverseContactPolynomial f b + reverseContactPolynomial (1 - b) (1 - f) =
      -reverseCubic v / 44500000 + C * r^2 := by unfold reverseContactPolynomial reverseCubic C r v; ring
  have eD : reverseContactPolynomial f b - reverseContactPolynomial (1 - b) (1 - f) = r * J := by
    unfold reverseContactPolynomial J r v
    ring
  have hC : C ≤ 7 / 8 := by dsimp [C]; linarith only [hv₁]
  have hC₀ : 0 ≤ C := by dsimp [C]; linarith only [hv]
  have hJ : 3 / 8 < J := by
    have h₁ := mul_nonneg hv (show 0 ≤ 46615 - 55625 * v by linarith only [hv₁])
    dsimp [J]
    nlinarith only [h₁, sq_nonneg r]
  have hCJ : C * |r| ≤ J := by
    have hu := mul_le_mul hC hr.le (abs_nonneg r) (by norm_num)
    linarith only [hu, hJ]
  have hProd := mul_le_mul_of_nonneg_right hCJ (abs_nonneg r)
  have he : C * |r| * |r| = C * r^2 := by
    rw [mul_assoc, ← pow_two, sq_abs]
  rw [he] at hProd
  have hSD : |reverseContactPolynomial f b - reverseContactPolynomial (1 - b) (1 - f)| ≤
      reverseContactPolynomial f b + reverseContactPolynomial (1 - b) (1 - f) := by
    exact abs_le.2 ⟨by linarith only [hF], by linarith only [hF']⟩
  have hJ₀ : 0 < J := (by norm_num : (0 : ℝ) < 3 / 8).trans hJ
  rw [eS, eD, abs_mul, abs_of_pos hJ₀, mul_comm |r|] at hSD
  have hp : 0 < reverseCubic v / 44500000 := div_pos (reverseCubic_pos hv) (by norm_num)
  rw [neg_div] at hSD
  linarith only [hProd, hSD, hp]

end Heilbronn.Ten.OppositeCorners
