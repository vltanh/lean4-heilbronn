module

public import Heilbronn.Nine.EightBoundary.BoundaryBounds

/-!
# The eight-boundary double wedge without neighbouring corner caps

Seven oriented areas, the boundary budgets and the largest-gap bound exclude
class R5 at doubled threshold `7/64`. The argument eliminates the coordinates
in favour of `u = (7/64)/(h-a)` and `R = e-d`. A quadratic numerator is positive
on the resulting domain: a discriminant comparison handles `R ≤ 5/8`, and
monotonicity in `u` followed by a quintic bound handles `R ≥ 5/8`.

The proof uses ordinary real inequalities and polynomial identities. It has
no certificate rows or polynomial-certificate checker.
-/

@[expose] public section
noncomputable section

namespace Heilbronn.Nine.EightBoundary

/-- The numerator obtained by inserting the right-wedge lower bound for `x`
into the weighted area inequality. -/
private def noCapNumerator (R u : ℝ) : ℝ :=
  (R + 1 / 7) * (7 / 64) * (1 + 2 * u) +
    (1 - R - 1 / 7) * u * (7 / 64 + R * u) - (7 / 64 + R * u) / 2

/-- The discriminant gap on the lower range, bounded by its endpoint
interpolation plus a nonnegative cubic remainder. -/
private theorem noCap_low_cubic {R : ℝ} (hR : 7 / 19 ≤ R) (hR1 : R ≤ 5 / 8) :
    0 < -12544 * R ^ 3 + 10857 * R ^ 2 - 1040 * R - 448 := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.2 hR) (sub_nonneg.2 hR1))
    (show 0 ≤ 12544 * R + 30485 / 19 by linarith only [hR])
  nlinarith only [h, hR, hR1]

/-- Shift `R` by `5/8`; the two negative terms are bounded using
`0 ≤ R-5/8 ≤ 1/16`, leaving a positive constant. -/
private theorem noCap_high_quintic {R : ℝ} (hR : 5 / 8 ≤ R) (hR1 : R ≤ 11 / 16) :
    0 < -14336 * R ^ 5 + 33792 * R ^ 4 - 27712 * R ^ 3 + 8928 * R ^ 2 - 721 * R - 49 := by
  let w := R - 5 / 8
  have hw : 0 ≤ w := sub_nonneg.2 hR
  have hw1 : w ≤ 1 / 16 := by dsimp [w]; linarith only [hR1]
  have hw2 : w ^ 2 ≤ 1 / 256 := by
    have := pow_le_pow_left₀ hw hw1 2
    norm_num at this
    exact this
  have hw3 : w ^ 3 ≤ 1 / 4096 := by
    have := pow_le_pow_left₀ hw hw1 3
    norm_num at this
    exact this
  have hcoef : 0 < 1168 + 768 * w - 11008 * w ^ 2 - 14336 * w ^ 3 := by
    nlinarith only [hw, hw2, hw3]
  have hid : -14336 * R ^ 5 + 33792 * R ^ 4 - 27712 * R ^ 3 + 8928 * R ^ 2 - 721 * R - 49 =
      181 / 16 + 53 / 2 * w + w ^ 2 * (1168 + 768 * w - 11008 * w ^ 2 - 14336 * w ^ 3) := by
    dsimp [w]; ring
  rw [hid]
  positivity

/-- The side-budget domain forces the quadratic numerator to be positive. -/
private theorem noCap_scalar {R u : ℝ} (hu : 0 < u) (hR : 7 / 19 ≤ R) (hR1 : R ≤ 11 / 16)
    (hbudget : u * (R * (1 - R)) ≤ R * (1 - R) - 7 / 64 * (1 + R)) :
    0 < noCapNumerator R u := by
  have hR0 : 0 < R := by linarith only [hR]
  have hRsub : 0 < 1 - R := by linarith only [hR1]
  have hK : 0 < 1 - R - 1 / 7 := by linarith only [hR1]
  by_cases hlow : R ≤ 5 / 8
  · have hP := noCap_low_cubic hR hlow
    have hid :
        4 * (1 - R - 1 / 7) * R * noCapNumerator R u =
          (2 * (1 - R - 1 / 7) * (7 / 64 + R * u) - (11 * R + 4) / 64) ^ 2 +
            (-12544 * R ^ 3 + 10857 * R ^ 2 - 1040 * R - 448) / 28672 := by
      dsimp [noCapNumerator]; ring
    have hpos : 0 < 4 * (1 - R - 1 / 7) * R * noCapNumerator R u := by
      rw [hid]
      positivity
    exact pos_of_mul_pos_right hpos (by positivity)
  · have hhigh : 5 / 8 ≤ R := le_of_not_ge hlow
    let D := (R * (1 - R) - 7 / 64 * (1 + R)) / (R * (1 - R))
    have hden : 0 < R * (1 - R) := mul_pos hR0 hRsub
    have huD : u ≤ D := (le_div_iff₀ hden).2 hbudget
    have hD : 0 < D := hu.trans_le huD
    have hD1 : D ≤ 1 / 4 := by
      dsimp [D]
      rw [div_le_iff₀ hden]
      nlinarith only [mul_nonneg (sub_nonneg.2 hhigh)
        (show 0 ≤ 48 * R - 11 by linarith only [hhigh])]
    have hu1 : u ≤ 1 / 4 := huD.trans hD1
    have hcoef : (1 - R - 1 / 7) * R * (u + D) + (56 - 175 * R) / 448 < 0 := by
      have h₁ := mul_le_mul_of_nonneg_left (show u + D ≤ 1 / 2 by linarith only [hu1, hD1])
        (mul_nonneg hK.le hR0.le)
      have h₂ := mul_nonneg (sub_nonneg.2 hhigh)
        (show 0 ≤ 224 * R + 123 by positivity)
      nlinarith only [h₁, h₂]
    have hmon : noCapNumerator R D ≤ noCapNumerator R u := by
      have hid : noCapNumerator R u - noCapNumerator R D =
          (u - D) * ((1 - R - 1 / 7) * R * (u + D) + (56 - 175 * R) / 448) := by
        dsimp [noCapNumerator]; ring
      have hn := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 huD) hcoef.le
      rw [← hid] at hn
      linarith only [hn]
    have hid : noCapNumerator R D * (14336 * R * (1 - R) ^ 2) =
        -14336 * R ^ 5 + 33792 * R ^ 4 - 27712 * R ^ 3 + 8928 * R ^ 2 - 721 * R - 49 := by
      dsimp [noCapNumerator, D]
      field_simp [hR0.ne', hRsub.ne']
      ring
    have hpoly := noCap_high_quintic hhigh hR1
    have hpos : 0 < noCapNumerator R D := pos_of_mul_pos_left (by rwa [hid]) (by positivity)
    exact hpos.trans_le hmon

/-- The seven oriented area bounds forced by the no-cap placement are
incompatible with the boundary budgets and gaps. -/
theorem no_corner_cap_false {a b c d e f g h x y : ℝ} (H : BoundaryBounds a b c d e f g h x y)
    (oCF : 7 / 64 ≤ sarea (c, 0) (f, 1) (x, y))
    (oEA : 7 / 64 ≤ sarea (1, e) (0, a) (x, y))
    (oHD : 7 / 64 ≤ sarea (0, h) (1, d) (x, y))
    (oFB : 7 / 64 ≤ sarea (f, 1) (b, 0) (x, y))
    (oGC : 7 / 64 ≤ sarea (g, 1) (c, 0) (x, y))
    (oBE : 7 / 64 ≤ sarea (b, 0) (1, e) (x, y))
    (oDG : 7 / 64 ≤ sarea (1, d) (g, 1) (x, y)) : False := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, hd, hde, he, hg, hgf, hf⟩ := H.hA
  let L := h - a
  let B := c - b
  let R := e - d
  let T := f - g
  have hL : 0 < L := sub_pos.2 hah
  have hB : 0 < B := sub_pos.2 hbc
  have hR : 0 < R := sub_pos.2 hde
  have hT : 0 < T := sub_pos.2 hgf
  obtain ⟨u, huL⟩ : ∃ u : ℝ, u * L = 7 / 64 :=
    ⟨(7 / 64) / L, div_mul_cancel₀ _ hL.ne'⟩
  obtain ⟨v, hvR⟩ : ∃ v : ℝ, v * R = 7 / 64 :=
    ⟨(7 / 64) / R, div_mul_cancel₀ _ hR.ne'⟩
  obtain ⟨p, hpB⟩ : ∃ p : ℝ, p * B = 7 / 64 :=
    ⟨(7 / 64) / B, div_mul_cancel₀ _ hB.ne'⟩
  obtain ⟨q, hqT⟩ : ∃ q : ℝ, q * T = 7 / 64 :=
    ⟨(7 / 64) / T, div_mul_cancel₀ _ hT.ne'⟩
  have hu : 0 < u := pos_of_mul_pos_left (by rw [huL]; norm_num) hL.le
  have hv : 0 < v := pos_of_mul_pos_left (by rw [hvR]; norm_num) hR.le
  have hp : 0 < p := pos_of_mul_pos_left (by rw [hpB]; norm_num) hB.le
  have hq : 0 < q := pos_of_mul_pos_left (by rw [hqT]; norm_num) hT.le
  have hbu : u ≤ b := le_of_mul_le_mul_right (by rw [huL]; exact H.t1) hL
  have hgu : u ≤ g := le_of_mul_le_mul_right (by rw [huL]; exact H.t8) hL
  have hvc : v ≤ 1 - c := le_of_mul_le_mul_right (by rw [hvR]; exact H.t4) hR
  have hvf : v ≤ 1 - f := le_of_mul_le_mul_right (by rw [hvR]; exact H.t5) hR
  have hpd : p ≤ d := le_of_mul_le_mul_right (by rw [hpB]; exact H.t3) hB
  have hqe : q ≤ 1 - e := le_of_mul_le_mul_right (by rw [hqT]; exact H.t6) hT
  have hBK : B ≤ 1 - u - v := by dsimp [B]; linarith only [hbu, hvc]
  have hTK : T ≤ 1 - u - v := by dsimp [T]; linarith only [hgu, hvf]
  have hK : 0 < 1 - u - v := hB.trans_le hBK
  have hsum : p + q ≤ 1 - R := by dsimp [R]; linarith only [hpd, hqe]
  have hbudget₁ : 2 * (7 / 64) ≤ (1 - R) * (1 - u - v) := by
    have h₁ := mul_le_mul_of_nonneg_left hBK hp.le
    have h₂ := mul_le_mul_of_nonneg_left hTK hq.le
    have h₃ := mul_le_mul_of_nonneg_right hsum hK.le
    nlinarith only [h₁, h₂, h₃, hpB, hqT]
  have hbudget : u * (R * (1 - R)) ≤ R * (1 - R) - 7 / 64 * (1 + R) := by
    have h := mul_le_mul_of_nonneg_left hbudget₁ hR.le
    have heq := congrArg (· * (1 - R)) hvR
    nlinarith only [h, heq]
  simp only [sarea] at oCF oEA oHD oFB oGC oBE oDG
  have hwed : L * (1 - x) + 2 * (7 / 64) ≤ R * x := by
    dsimp [L, R]
    nlinarith only [oEA, oHD]
  have hupper : x ≤ 1 - v - 7 / 64 := by
    nlinarith only [oCF, mul_nonneg (sub_nonneg.2 hvc) (sub_pos.2 H.hy1).le,
      mul_nonneg (sub_nonneg.2 hvf) H.hy0.le]
  have hRlow : 7 / 19 ≤ R := by
    have h₁ := mul_le_mul_of_nonneg_left hupper hR.le
    nlinarith only [hwed, h₁, hvR, mul_nonneg hL.le (sub_pos.2 H.hx1).le]
  have hRhigh : R ≤ 11 / 16 := H.gR
  have hd7 : 1 / 7 ≤ d := by
    nlinarith only [H.t3, mul_le_mul_of_nonneg_left H.gB hd.le]
  have he7 : 1 / 7 ≤ 1 - e := by
    nlinarith only [H.t6, mul_le_mul_of_nonneg_left H.gT (sub_pos.2 he).le]
  let W := b * (1 - y) + g * y
  let Z := x - W
  let P := b * (e - y) + g * (y - d)
  have hZ : 3 * (7 / 64) ≤ Z := by
    dsimp [Z, W]
    nlinarith only [oCF, oFB, oGC]
  have hweighted : (R + 1 / 7) * W + (1 - R - 1 / 7) * u ≤ (1 + R) * W - P := by
    have h₁ := mul_nonneg (sub_nonneg.2 hbu)
      (show 0 ≤ 1 - e - 1 / 7 * (1 - y) by linarith only [he7, H.hy0])
    have h₂ := mul_nonneg (sub_nonneg.2 hgu)
      (show 0 ≤ d - 1 / 7 * y by linarith only [hd7, H.hy1])
    dsimp [R, W, P]
    nlinarith only [h₁, h₂]
  have htotal : (R + 1 / 7) * x + (1 - R - 1 / 7) * u ≤ 1 / 2 := by
    dsimp [R, W, P] at hweighted
    dsimp [Z, W] at hZ
    dsimp [R]
    nlinarith only [oBE, oDG, hweighted, hZ]
  have hxlower : 7 / 64 * (1 + 2 * u) ≤ x * (7 / 64 + R * u) := by
    have h := mul_le_mul_of_nonneg_left hwed hu.le
    have heq := congrArg (· * x) huL
    nlinarith only [h, huL, heq]
  have hnum : noCapNumerator R u ≤ 0 := by
    have h₁ := mul_le_mul_of_nonneg_right htotal
      (show 0 ≤ 7 / 64 + R * u by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hxlower
      (show 0 ≤ R + 1 / 7 by positivity)
    dsimp [noCapNumerator]
    nlinarith only [h₁, h₂]
  exact (noCap_scalar hu hRlow hRhigh hbudget).not_ge hnum

end Heilbronn.Nine.EightBoundary
