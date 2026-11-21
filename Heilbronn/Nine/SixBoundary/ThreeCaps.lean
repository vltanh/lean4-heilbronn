module

public import Heilbronn.Nine.Setup.Families

/-! # Three occupied corner caps

In family N, `X` is in the corner cap beyond `CD`, `Y` beyond `FH`, and
`Q` beyond `DF`. Eight oriented triangle bounds suffice to give minimum
area below `7/128 < A₀`. No convexity assumption or certificate is used.

The two occupied side caps and Cauchy--Schwarz force `d,f > 1/2` and
`a,b ≥ 7/50`. Move the outer point upwards in its two area inequalities;
the `DFQ` bound then gives `r ≥ 1/2 + (7/64)/(1-d)`. Eliminate the height
of the side point using `BCX`, and its horizontal coordinate using `CXD`.
The remaining `XDQ` bound would force a quadratic in `c-7/50` to be
nonpositive. Its discriminant is negative: after clearing positive
denominators the gap is an explicitly positive quintic in `d`.

This geometric argument replaces the three cubic-certificate cells in
the archived proof, with eight of their nine area bounds. The quintic is
handled by two shift identities at `d = 5/8`, without coefficient tables
or a polynomial-certificate checker.
-/

@[expose] public section
noncomputable section
namespace Heilbronn.Nine.SixBoundaryThreeCaps

section Facts

variable {a h b c d f x y z w r t : ℝ}

/-! The positions forced by the caps, and the consequences of single area bounds `≥ s`. -/

theorem y_le_d (hd : 0 < d) (hc : c < 1) (hx1 : x ≤ 1)
    (hXc : 0 ≤ (x - c) * (d - 0) - (y - 0) * (1 - c)) : y ≤ d := by nlinarith
theorem c_le_x (hd : 0 < d) (hc : c < 1) (hy0 : 0 ≤ y)
    (hXc : 0 ≤ (x - c) * (d - 0) - (y - 0) * (1 - c)) : c ≤ x := by nlinarith
theorem z_le_f (hh : h < 1) (hf : 0 < f) (hw1 : w ≤ 1)
    (hYc : 0 ≤ (z - f) * (h - 1) - (w - 1) * (0 - f)) : z ≤ f := by nlinarith
theorem d_le_t (hf : f < 1) (hd : d < 1) (hr1 : r ≤ 1)
    (hQc : 0 ≤ (r - 1) * (1 - d) - (t - d) * (f - 1)) : d ≤ t := by nlinarith
theorem f_le_r (hf : f < 1) (hd : d < 1) (ht1 : t ≤ 1)
    (hQc : 0 ≤ (r - 1) * (1 - d) - (t - d) * (f - 1)) : f ≤ r := by nlinarith

end Facts

/-- The geometric hypotheses: the anchors, the square, the cap positions and the
nine oriented area bounds. -/
structure Hyps (a h b c d f x y z w r t : ℝ) : Prop where
  ha : 0 < a
  hah : a < h
  hh : h < 1
  hb : 0 < b
  hbc : b < c
  hc : c < 1
  had : a ≤ d
  hdh : d ≤ h
  hbf : b ≤ f
  hfc : f ≤ c
  hx0 : 0 ≤ x
  hx1 : x ≤ 1
  hy0 : 0 ≤ y
  hy1 : y ≤ 1
  hz0 : 0 ≤ z
  hz1 : z ≤ 1
  hw0 : 0 ≤ w
  hw1 : w ≤ 1
  hr0 : 0 ≤ r
  hr1 : r ≤ 1
  ht0 : 0 ≤ t
  ht1 : t ≤ 1
  hyd : y ≤ d
  hxc : c ≤ x
  hzf : z ≤ f
  htd : d ≤ t
  hrf : f ≤ r
  cABC : 2 * (7 / 128) ≤ a * (c - b)
  cABH : 2 * (7 / 128) ≤ b * (h - a)
  cAYH : 2 * (7 / 128) ≤ z * (h - a)
  cBCX : 2 * (7 / 128) ≤ (c - b) * y
  cCXD : 2 * (7 / 128) ≤ (x - c) * (d - 0) - (y - 0) * (1 - c)
  cXDQ : 2 * (7 / 128) ≤ (1 - x) * (t - d) + (d - y) * (1 - r)
  cDFQ : 2 * (7 / 128) ≤ (r - 1) * (1 - d) - (t - d) * (f - 1)
  cFYH : 2 * (7 / 128) ≤ (z - f) * (h - 1) - (w - 1) * (0 - f)

/-- The consequences of single area bounds. -/
theorem Hyps.derived {a h b c d f x y z w r t : ℝ} (H : Hyps a h b c d f x y z w r t) :
    h - a - 7 / 64 ≥ 0 ∧ c - b - 7 / 64 ≥ 0 ∧ x - c - 7 / 64 ≥ 0 ∧ w - h - 7 / 64 ≥ 0 ∧
      d - y - 7 / 64 ≥ 0 ∧ f - z - 7 / 64 ≥ 0 ∧ y - 7 / 64 ≥ 0 ∧ z - 7 / 64 ≥ 0 := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc, hx0, hx1, hy0, hy1, hz0, hz1, hw0, hw1,
    hr0, hr1, ht0, ht1, hyd, hxc, hzf, htd, hrf, cABC, cABH, cAYH, cBCX, cCXD, cXDQ, cDFQ,
    cFYH⟩ := H
  have hwh' : 2 * (7 / 128) ≤ f * (w - h) := by
    linarith [mul_nonneg hz0 (sub_nonneg.2 hh.le)]
  have hwh : h ≤ w := by
    by_contra hc'
    push Not at hc'
    linarith [mul_pos (lt_of_lt_of_le hb hbf) (sub_pos.2 hc')]
  have e5' : 2 * (7 / 128) ≤ (1 - c) * (d - y) := by
    linarith [mul_nonneg (by linarith : (0:ℝ) ≤ d) (sub_nonneg.2 hx1)]
  have e6' : 2 * (7 / 128) ≤ (f - z) * (1 - h) := by
    linarith [mul_nonneg (by linarith : (0:ℝ) ≤ f) (sub_nonneg.2 hw1)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_nonneg (sub_nonneg.2 (hbc.trans hc).le) (sub_nonneg.2 hah.le)]
  · linarith [mul_nonneg (sub_nonneg.2 (hah.trans hh).le) (sub_nonneg.2 hbc.le)]
  · linarith [mul_nonneg (sub_nonneg.2 (hdh.trans_lt hh).le) (sub_nonneg.2 hxc),
      mul_nonneg (sub_nonneg.2 hc.le) hy0]
  · linarith [mul_nonneg (sub_nonneg.2 (hfc.trans_lt hc).le) (sub_nonneg.2 hwh)]
  · linarith [mul_nonneg (by linarith : (0:ℝ) ≤ c) (sub_nonneg.2 hyd)]
  · linarith [mul_nonneg (by linarith : (0:ℝ) ≤ h) (sub_nonneg.2 hzf)]
  · linarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - (c - b)) hy0]
  · linarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - (h - a)) hz0]


private theorem half_lt_of_cap {m α d y b : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hsum : m + α = 1 - b) (hb : 7 / 50 ≤ b)
    (hmy : 7 / 64 ≤ m * y) (hdy : 7 / 64 ≤ α * (d - y)) : 1 / 2 < d := by
  have h₁ : 7 / 64 * (m + α) ≤ d * (m * α) := by
    nlinarith only [mul_le_mul_of_nonneg_left hmy hα.le, mul_le_mul_of_nonneg_left hdy hm.le]
  have h₂ : 4 * (m * α) ≤ (m + α) ^ 2 := by nlinarith only [sq_nonneg (m - α)]
  have hp : 0 < m * α := mul_pos hm hα
  have h₃ : 4 * (7 / 64) ≤ d * (m + α) := by
    have h₄ := mul_le_mul_of_nonneg_right h₁ (add_pos hm hα).le
    have h₅ := mul_le_mul_of_nonneg_left h₂ (by norm_num : (0 : ℝ) ≤ 7 / 64)
    exact le_of_mul_le_mul_right (by nlinarith only [h₄, h₅]) hp
  by_contra hn
  have h₄ := mul_nonneg (sub_nonneg.2 (le_of_not_gt hn)) (show 0 ≤ 1 - b by linarith only [hsum, hm, hα])
  rw [hsum] at h₃
  nlinarith only [h₃, h₄, hb]

/-- Each occupied side cap forces its adjacent single contact past the
midpoint, by the two area budgets and Cauchy--Schwarz. -/
theorem Hyps.side_contacts_gt_half {a h b c d f x y z w r t : ℝ}
    (H : Hyps a h b c d f x y z w r t) : 1 / 2 < d ∧ 1 / 2 < f := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := H.derived
  have ha : 7 / 64 ≤ a := by
    have h₁ := mul_nonneg H.ha.le (show 0 ≤ 1 - (c - b) by linarith only [H.hb, H.hc])
    nlinarith only [H.cABC, h₁]
  have hb : 7 / 64 ≤ b := by
    have h₁ := mul_nonneg H.hb.le (show 0 ≤ 1 - (h - a) by linarith only [H.ha, H.hh])
    nlinarith only [H.cABH, h₁]
  have hh : h ≤ 1 - 7 / 64 := by linarith only [e₄, H.hw1]
  have hc : c ≤ 1 - 7 / 64 := by linarith only [e₃, H.hx1]
  have haM : 7 / 50 ≤ a := by
    have h₁ := mul_le_mul_of_nonneg_left (show c - b ≤ 1 - 2 * (7 / 64) by linarith only [hc, hb]) H.ha.le
    nlinarith only [H.cABC, h₁]
  have hbM : 7 / 50 ≤ b := by
    have h₁ := mul_le_mul_of_nonneg_left (show h - a ≤ 1 - 2 * (7 / 64) by linarith only [hh, ha]) H.hb.le
    nlinarith only [H.cABH, h₁]
  have hdarea : 7 / 64 ≤ (1 - c) * (d - y) := by
    have h₁ := mul_nonneg (show 0 ≤ d by linarith only [H.ha, H.had]) (sub_nonneg.2 H.hx1)
    nlinarith only [H.cCXD, h₁]
  have hfarea : 7 / 64 ≤ (1 - h) * (f - z) := by
    have h₁ := mul_nonneg (show 0 ≤ f by linarith only [H.hb, H.hbf]) (sub_nonneg.2 H.hw1)
    nlinarith only [H.cFYH, h₁]
  exact ⟨half_lt_of_cap (sub_pos.2 H.hbc) (sub_pos.2 H.hc) (by ring) hbM (by nlinarith only [H.cBCX]) hdarea,
    half_lt_of_cap (sub_pos.2 H.hah) (sub_pos.2 H.hh) (by ring) haM (by nlinarith only [H.cAYH]) hfarea⟩


private def capPolynomial (d : ℝ) : ℝ :=
  -331776 * d ^ 5 + 2651904 * d ^ 4 - 7489156 * d ^ 3 + 9032904 * d ^ 2 - 4857701 * d + 963200

private theorem capPolynomial_pos {d : ℝ} (hd1 : d ≤ 25 / 32) :
    0 < capPolynomial d := by
  by_cases hlow : d ≤ 5 / 8
  · let v := 5 / 8 - d
    have hv : 0 ≤ v := sub_nonneg.2 hlow
    have hid : capPolynomial d =
        331776 * v ^ 5 + 1615104 * v ^ 4 + 2155396 * v ^ 3 + 792273 / 2 * v ^ 2 +
          100811 / 16 * v + 27595 / 128 := by dsimp [capPolynomial, v]; ring
    rw [hid]; positivity
  · let w := d - 5 / 8
    have hw : 0 ≤ w := by dsimp [w]; linarith only [hlow]
    have hw1 : w ≤ 5 / 32 := by dsimp [w]; linarith only [hd1]
    have hw3 : w ^ 3 ≤ 125 / 32768 := by
      have h := pow_le_pow_left₀ hw hw1 3
      norm_num at h
      exact h
    have hcoef : 0 ≤ 792273 / 2 - 51200 - 2155396 * w - 331776 * w ^ 3 := by
      nlinarith only [hw1, hw3]
    have hid : capPolynomial d =
        51200 * (w - 1 / 16) ^ 2 + 1589 / 16 * w + 1995 / 128 +
          w ^ 2 * (792273 / 2 - 51200 - 2155396 * w - 331776 * w ^ 3) + 1615104 * w ^ 4 := by
      dsimp [capPolynomial, w]; ring
    rw [hid]; positivity

private theorem cap_quadratic_false {d V : ℝ} (hd : 1 / 2 < d) (hd1 : d ≤ 25 / 32)
    (hquad : (1 - d) * V ^ 2 -
      ((1 - d) * (1 - 7 / 50) + d * (1 / 2 - (7 / 64) / (1 - d)) - 7 / 64) * V +
        7 / 64 * ((1 - d) * (1 - 7 / 50) / d + (1 / 2 - (7 / 64) / (1 - d))) ≤ 0) : False := by
  have hd0 : 0 < d := by linarith only [hd]
  have hA : 0 < 1 - d := by linarith only [hd1]
  let A := 1 - d
  let K := A * (1 - 7 / 50) + d * (1 / 2 - (7 / 64) / A) - 7 / 64
  let C := 7 / 64 * (A * (1 - 7 / 50) / d + (1 / 2 - (7 / 64) / A))
  have hid : (4 * A * C - K ^ 2) * (2560000 * d * A ^ 2) = capPolynomial d := by
    dsimp [A, C, K, capPolynomial]
    field_simp [hd0.ne', hA.ne']
    ring
  have hdisc : 0 < 4 * A * C - K ^ 2 :=
    pos_of_mul_pos_left (by rw [hid]; exact capPolynomial_pos hd1) (by positivity)
  have hn : 4 * A * (A * V ^ 2 - K * V + C) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hquad
  have hid' : 4 * A * (A * V ^ 2 - K * V + C) = (2 * A * V - K) ^ 2 + (4 * A * C - K ^ 2) := by ring
  rw [hid'] at hn
  nlinarith only [hn, hdisc, sq_nonneg (2 * A * V - K)]

/-- Eliminate the two outer coordinates using their corner-area budgets.
The remaining quadratic in `c-7/50` has negative discriminant. -/
theorem three_caps_area_false {a h b c d f x y z w r t : ℝ}
    (H : Hyps a h b c d f x y z w r t) : False := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := H.derived
  obtain ⟨hdhalf, hfhalf⟩ := H.side_contacts_gt_half
  have hd : 0 < d := by linarith only [hdhalf]
  have hd1 : d < 1 := H.hdh.trans_lt H.hh
  let A := 1 - d
  have hA : 0 < A := sub_pos.2 hd1
  have ha : 7 / 64 ≤ a := by
    have h₁ := mul_nonneg H.ha.le (show 0 ≤ 1 - (c - b) by linarith only [H.hb, H.hc])
    nlinarith only [H.cABC, h₁]
  have hh : h ≤ 1 - 7 / 64 := by linarith only [e₄, H.hw1]
  have hb : 7 / 50 ≤ b := by
    have h₁ := mul_le_mul_of_nonneg_left (show h - a ≤ 1 - 2 * (7 / 64) by linarith only [hh, ha]) H.hb.le
    nlinarith only [H.cABH, h₁]
  let V := c - 7 / 50
  have hV : 0 < V := by dsimp [V]; linarith only [H.hbc, hb]
  obtain ⟨Z, hZV⟩ : ∃ Z : ℝ, Z * V = 7 / 64 :=
    ⟨(7 / 64) / V, div_mul_cancel₀ _ hV.ne'⟩
  have hZ : 0 < Z := pos_of_mul_pos_left (by rw [hZV]; norm_num) hV.le
  have hZy : Z ≤ y := by
    apply le_of_mul_le_mul_right (a := V) _ hV
    have h₁ := mul_nonneg (show 0 ≤ b - 7 / 50 by linarith only [hb]) H.hy0
    dsimp [V] at *
    nlinarith only [H.cBCX, hZV, h₁]
  -- Moving Q upwards increases both relevant corner areas.
  have hQr : 7 / 64 ≤ A * (r - f) := by
    have h₁ := mul_nonneg (sub_nonneg.2 H.ht1)
      (show 0 ≤ 1 - f by linarith only [H.hfc, H.hc])
    dsimp [A]
    nlinarith only [H.cDFQ, h₁]
  obtain ⟨U, hUA⟩ : ∃ U : ℝ, U * A = 7 / 64 :=
    ⟨(7 / 64) / A, div_mul_cancel₀ _ hA.ne'⟩
  have hU : 0 < U := pos_of_mul_pos_left (by rw [hUA]; norm_num) hA.le
  have hUr : U ≤ r - f := le_of_mul_le_mul_right (by nlinarith only [hUA, hQr]) hA
  have hUrhalf : U + 1 / 2 ≤ r := by linarith only [hUr, hfhalf]
  have hB : 0 ≤ 1 / 2 - U := by linarith only [hUrhalf, H.hr1]
  have hdhigh : d ≤ 25 / 32 := by
    have h₁ := mul_le_mul_of_nonneg_right (show U ≤ 1 / 2 by linarith only [hB]) hA.le
    dsimp [A] at h₁
    nlinarith only [h₁, hUA]
  -- The right side-cap area bounds x, while its base bounds y.
  have hx : 7 / 64 + (1 - c) * Z ≤ d * (x - c) := by
    have h₁ := mul_le_mul_of_nonneg_left hZy (sub_pos.2 H.hc).le
    nlinarith only [H.cCXD, h₁]
  have hcorner : 7 / 64 ≤ A * (1 - x) + (d - Z) * (1 / 2 - U) := by
    have h₁ := mul_nonneg (sub_nonneg.2 H.ht1) (sub_nonneg.2 H.hx1)
    have h₂ := mul_le_mul_of_nonneg_left (show 1 - r ≤ 1 / 2 - U by linarith only [hUrhalf])
      (sub_nonneg.2 H.hyd)
    have h₃ := mul_le_mul_of_nonneg_right (show d - y ≤ d - Z by linarith only [hZy]) hB
    dsimp [A]
    nlinarith only [H.cXDQ, h₁, h₂, h₃]
  have hquad0 : A * V ^ 2 - (A * (1 - 7 / 50) + d * (1 / 2 - U) - 7 / 64) * V +
      7 / 64 * (A * (1 - 7 / 50) / d + (1 / 2 - U)) ≤ 0 := by
    have h₁ := mul_le_mul_of_nonneg_left hx hA.le
    have h₂ := mul_le_mul_of_nonneg_left hcorner hd.le
    have h₃ : d * (7 / 64) ≤ d * A * (1 - c) - A * (7 / 64 + (1 - c) * Z) +
        d * (d - Z) * (1 / 2 - U) := by
      nlinarith only [h₁, h₂]
    have h₄ := mul_le_mul_of_nonneg_right h₃ hV.le
    have heq₁ := congrArg (· * (A * (1 - c) + d * (1 / 2 - U))) hZV
    have heq₂ : (A * (1 - 7 / 50) / d) * d = A * (1 - 7 / 50) := div_mul_cancel₀ _ hd.ne'
    have hn : (A * V ^ 2 - (A * (1 - 7 / 50) + d * (1 / 2 - U) - 7 / 64) * V +
        7 / 64 * (A * (1 - 7 / 50) / d + (1 / 2 - U))) * d ≤ 0 := by
      dsimp [V] at *
      nlinarith only [h₄, heq₁, heq₂, hZV]
    exact nonpos_of_mul_nonpos_left hn hd
  have hUdef : U = (7 / 64) / A := (eq_div_iff hA.ne').2 hUA
  rw [hUdef] at hquad0
  exact cap_quadratic_false hdhalf hdhigh hquad0


/-- **Three occupied caps.** If `X`, `Y`, `Q` lie in the closed corner caps beyond `CD`, `FH`
and `DF` of the family-N anchors, some triangle of the nine points has area below `7/128`. -/
theorem three_caps {a h b c d f : ℝ} (hN : NAnchors a h b c d f) {X Y Q : Point}
    (hX : X ∈ unitSquare) (hY : Y ∈ unitSquare) (hQ : Q ∈ unitSquare)
    (hXc : 0 ≤ Heilbronn.sarea (c, 0) X (1, d)) (hYc : 0 ≤ Heilbronn.sarea (f, 1) Y (0, h))
    (hQc : 0 ≤ Heilbronn.sarea (1, d) Q (f, 1)) :
    minTriangleArea (nConfig a h b c d f X Y Q) < 7 / 128 := by
  obtain ⟨x, y⟩ := X
  obtain ⟨z, w⟩ := Y
  obtain ⟨r, t⟩ := Q
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc⟩ := hN
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hX
  obtain ⟨hz0, hz1, hw0, hw1⟩ := hY
  obtain ⟨hr0, hr1, ht0, ht1⟩ := hQ
  simp only [Heilbronn.sarea] at hXc hYc hQc
  by_contra hlt
  have hm : (7 / 128 : ℝ) ≤ minTriangleArea (nConfig a h b c d f (x, y) (z, w) (r, t)) :=
    not_lt.1 hlt
  have ht : (0 : ℝ) < 7 / 128 := by norm_num
  have hyd := y_le_d (by linarith) hc hx1 hXc
  have hxc := c_le_x (by linarith) hc hy0 hXc
  have hzf := z_le_f hh (by linarith) hw1 hYc
  have htd := d_le_t (by linarith) (by linarith) hr1 hQc
  have hrf := f_le_r (by linarith) (by linarith) ht1 hQc
  refine three_caps_area_false (a := a) (h := h) (b := b) (c := c) (d := d) (f := f) (x := x) (y := y)
    (z := z) (w := w) (r := r) (t := t) ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc, hx0, hx1,
    hy0, hy1, hz0, hz1, hw0, hw1, hr0, hr1, ht0, ht1, hyd, hxc, hzf, htd, hrf, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · have := two_mul_le_sarea_of_nonneg ht (p := (0, a)) (q := (b, 0)) (r := (c, 0))
      (by simp only [Heilbronn.sarea]; nlinarith) (area_of_le_min hm 0 2 3)
    simp only [Heilbronn.sarea] at this; linarith
  · have := two_mul_le_sarea_of_nonneg ht (p := (0, a)) (q := (b, 0)) (r := (0, h))
      (by simp only [Heilbronn.sarea]; nlinarith) (area_of_le_min hm 0 2 1)
    simp only [Heilbronn.sarea] at this; linarith
  · have := two_mul_le_sarea_of_nonneg ht (p := (0, a)) (q := (z, w)) (r := (0, h))
      (by simp only [Heilbronn.sarea]; nlinarith) (area_of_le_min hm 0 7 1)
    simp only [Heilbronn.sarea] at this; linarith
  · have := two_mul_le_sarea_of_nonneg ht (p := (b, 0)) (q := (c, 0)) (r := (x, y))
      (by simp only [Heilbronn.sarea]; nlinarith) (area_of_le_min hm 2 3 6)
    simp only [Heilbronn.sarea] at this; linarith
  · have := two_mul_le_sarea_of_nonneg ht (p := (c, 0)) (q := (x, y)) (r := (1, d))
      (by simp only [Heilbronn.sarea]; linarith) (area_of_le_min hm 3 6 4)
    simp only [Heilbronn.sarea] at this; linarith
  · have := two_mul_le_sarea_of_nonneg ht (p := (x, y)) (q := (1, d)) (r := (r, t))
      (by simp only [Heilbronn.sarea]; nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 htd),
        mul_nonneg (sub_nonneg.2 hyd) (sub_nonneg.2 hr1)]) (area_of_le_min hm 6 4 8)
    simp only [Heilbronn.sarea] at this; linarith
  · have := sarea_le_of_nonpos ht (p := (1, d)) (q := (f, 1)) (r := (r, t))
      (by simp only [Heilbronn.sarea]; linarith) (area_of_le_min hm 4 5 8)
    simp only [Heilbronn.sarea] at this; linarith
  · have := two_mul_le_sarea_of_nonneg ht (p := (f, 1)) (q := (z, w)) (r := (0, h))
      (by simp only [Heilbronn.sarea]; linarith) (area_of_le_min hm 5 7 1)
    simp only [Heilbronn.sarea] at this; linarith

end Heilbronn.Nine.SixBoundaryThreeCaps
