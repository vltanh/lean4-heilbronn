module
public import Heilbronn.Nine.Setup.Families
/-! # A scalar exclusion of a side cap beside a triangular opposite cap

With `s = 8/73`, eliminate the outer point's height in `[DEF] ≥ 3s`
and `[XDE] ≥ s`. The side-base and side-cap areas then give a quadratic
in `V = c-1/8` that would have to be nonpositive. Its discriminant gap is
a positive cubic on `1/2 < d ≤ 5/8`, as seen by shifting `d` by `5/8`.

This replaces all six radial-word certificates for the side-two-top case.
The proof uses real inequalities and polynomial identities, without rows,
subdivision trees or a polynomial-certificate checker.
-/

@[expose] public section
noncomputable section
namespace Heilbronn.Nine.SixBoundarySideTwoTop

private def capPolynomial (d : ℝ) : ℝ :=
  -588289 * d ^ 3 + 1062018 * d ^ 2 - 641409 * d + 130816

private theorem capPolynomial_pos {d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d ≤ 5 / 8) :
    0 < capPolynomial d := by
  let v := 5 / 8 - d
  have hv : 0 ≤ v := sub_nonneg.2 hd1
  have hv1 : v ≤ 1 / 8 := by dsimp [v]; linarith only [hd]
  have hv2 : v ^ 2 ≤ 1 / 64 := by
    have := pow_le_pow_left₀ hv hv1 2
    norm_num at this
    exact this
  have hc : 0 < 594387 / 512 - 328191 / 8 * v ^ 2 := by nlinarith only [hv2]
  have hid : capPolynomial d =
      588289 * v ^ 3 + 210411 / 64 * v + (594387 / 512 - 328191 / 8 * v ^ 2) := by
    dsimp [capPolynomial, v]; ring
  rw [hid]; positivity

private theorem cap_quadratic_false {d V : ℝ} (hd : 1 / 2 < d) (hd1 : d ≤ 5 / 8)
    (hquad : (1 - d) * V ^ 2 -
      ((1 - d) * (7 / 8) + d * (7 / 8 - (24 / 73) / (1 - d)) - 8 / 73) * V +
        8 / 73 * ((1 - d) * (7 / 8) / d + (7 / 8 - (24 / 73) / (1 - d))) ≤ 0) : False := by
  have hd0 : 0 < d := by linarith only [hd]
  have hA : 0 < 1 - d := by linarith only [hd1]
  let A := 1 - d
  let K := A * (7 / 8) + d * (7 / 8 - (24 / 73) / A) - 8 / 73
  let C := 8 / 73 * (A * (7 / 8) / d + (7 / 8 - (24 / 73) / A))
  have hid : (4 * A * C - K ^ 2) * (341056 * d * A ^ 2) = capPolynomial d := by
    dsimp [A, C, K, capPolynomial]
    field_simp [hd0.ne', hA.ne']
    ring
  have hdisc : 0 < 4 * A * C - K ^ 2 :=
    pos_of_mul_pos_left (by rw [hid]; exact capPolynomial_pos hd.le hd1) (by positivity)
  have hn : 4 * A * (A * V ^ 2 - K * V + C) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hquad
  have hid' : 4 * A * (A * V ^ 2 - K * V + C) = (2 * A * V - K) ^ 2 + (4 * A * C - K ^ 2) := by ring
  rw [hid'] at hn
  nlinarith only [hn, hdisc, sq_nonneg (2 * A * V - K)]

/-- The side-base and side-cap areas are incompatible with a corner triangle
of doubled area `24/73` and the adjacent ear of doubled area `8/73`. -/
theorem side_two_top_area_false {b c d f x y ex ey : ℝ}
    (hb : 1 / 8 ≤ b) (hbc : b < c) (hc : c < 1) (hdhalf : 1 / 2 < d)
    (hd1 : d < 1) (hbf : b ≤ f) (hf : f < 1) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hyd : y ≤ d) (hex : ex ≤ 1) (hey : ey ≤ 1)
    (hBCX : 8 / 73 ≤ (c - b) * y)
    (hCXD : 8 / 73 ≤ d * (x - c) - (1 - c) * y)
    (hXDE : 8 / 73 ≤ (1 - x) * (ey - d) + (d - y) * (1 - ex))
    (hDEF : 24 / 73 ≤ (1 - d) * (ex - f) - (1 - f) * (1 - ey)) : False := by
  have hd : 0 < d := by linarith only [hdhalf]
  let A := 1 - d
  have hA : 0 < A := sub_pos.2 hd1
  let V := c - 1 / 8
  have hV : 0 < V := by dsimp [V]; linarith only [hbc, hb]
  obtain ⟨Z, hZV⟩ : ∃ Z : ℝ, Z * V = 8 / 73 :=
    ⟨(8 / 73) / V, div_mul_cancel₀ _ hV.ne'⟩
  have hZ : 0 < Z := pos_of_mul_pos_left (by rw [hZV]; norm_num) hV.le
  have hZy : Z ≤ y := by
    apply le_of_mul_le_mul_right (a := V) _ hV
    have h₁ := mul_nonneg (show 0 ≤ b - 1 / 8 by linarith only [hb]) hy
    dsimp [V] at *
    nlinarith only [hBCX, hZV, h₁]
  have hEr : 24 / 73 ≤ A * (ex - f) := by
    have h₁ := mul_nonneg (sub_nonneg.2 hey) (sub_pos.2 hf).le
    dsimp [A]
    nlinarith only [hDEF, h₁]
  obtain ⟨U, hUA⟩ : ∃ U : ℝ, U * A = 24 / 73 :=
    ⟨(24 / 73) / A, div_mul_cancel₀ _ hA.ne'⟩
  have hUr : U ≤ ex - f := le_of_mul_le_mul_right (by nlinarith only [hUA, hEr]) hA
  have hUr8 : U + 1 / 8 ≤ ex := by linarith only [hUr, hbf, hb]
  have hB : 0 ≤ 7 / 8 - U := by linarith only [hUr8, hex]
  have hdhigh : d ≤ 5 / 8 := by
    have h₁ := mul_le_mul_of_nonneg_right (show U ≤ 7 / 8 by linarith only [hB]) hA.le
    dsimp [A] at h₁
    nlinarith only [h₁, hUA]
  have hx : 8 / 73 + (1 - c) * Z ≤ d * (x - c) := by
    have h₁ := mul_le_mul_of_nonneg_left hZy (sub_pos.2 hc).le
    nlinarith only [hCXD, h₁]
  have hcorner : 8 / 73 ≤ A * (1 - x) + (d - Z) * (7 / 8 - U) := by
    have h₁ := mul_nonneg (sub_nonneg.2 hey) (sub_nonneg.2 hx1)
    have h₂ := mul_le_mul_of_nonneg_left (show 1 - ex ≤ 7 / 8 - U by linarith only [hUr8])
      (sub_nonneg.2 hyd)
    have h₃ := mul_le_mul_of_nonneg_right (show d - y ≤ d - Z by linarith only [hZy]) hB
    dsimp [A]
    nlinarith only [hXDE, h₁, h₂, h₃]
  have hquad0 : A * V ^ 2 - (A * (7 / 8) + d * (7 / 8 - U) - 8 / 73) * V +
      8 / 73 * (A * (7 / 8) / d + (7 / 8 - U)) ≤ 0 := by
    have h₁ := mul_le_mul_of_nonneg_left hx hA.le
    have h₂ := mul_le_mul_of_nonneg_left hcorner hd.le
    have h₃ : d * (8 / 73) ≤ d * A * (1 - c) - A * (8 / 73 + (1 - c) * Z) +
        d * (d - Z) * (7 / 8 - U) := by nlinarith only [h₁, h₂]
    have h₄ := mul_le_mul_of_nonneg_right h₃ hV.le
    have heq₁ := congrArg (· * (A * (1 - c) + d * (7 / 8 - U))) hZV
    have heq₂ : (A * (7 / 8) / d) * d = A * (7 / 8) := div_mul_cancel₀ _ hd.ne'
    have hn : (A * V ^ 2 - (A * (7 / 8) + d * (7 / 8 - U) - 8 / 73) * V +
        8 / 73 * (A * (7 / 8) / d + (7 / 8 - U))) * d ≤ 0 := by
      dsimp [V] at *
      nlinarith only [h₄, heq₁, heq₂, hZV]
    exact nonpos_of_mul_nonpos_left hn hd
  have hUdef : U = (24 / 73) / A := (eq_div_iff hA.ne').2 hUA
  rw [hUdef] at hquad0
  exact cap_quadratic_false hdhalf hdhigh hquad0

end Heilbronn.Nine.SixBoundarySideTwoTop
