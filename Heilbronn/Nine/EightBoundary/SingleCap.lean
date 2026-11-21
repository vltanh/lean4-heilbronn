module

public import Heilbronn.Nine.EightBoundary.BoundaryBounds

/-! # A single corner cap beside a double wedge

The eight-boundary class R2 is excluded by comparing upper and lower bounds
for `X = 1-x`, with `L = h-a` and `R = e-d`. Eliminating the height between
two oriented triangle bounds and using the boundary budgets gives a quadratic
in `L`. Its discriminant bounds `X` on four ranges of `R`. The opposite
corner areas give incompatible lower bounds on those same ranges.

The proof uses real inequalities and explicit cubic identities, with no
certificate rows or polynomial-certificate checker. It follows the geometric
argument in Section 9 of `archive/nine/proof/EIGHT_BOUNDARY.md`; the upper
bound is checked by the quadratic discriminant in place of square roots.
-/

@[expose] public section
noncomputable section

namespace Heilbronn.Nine.EightBoundary

private theorem segment_quadratic_pos {A B C D lo hi x : ℝ} (hlohi : lo < hi)
    (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hleft : 0 < C * lo + D - (A * lo - B) ^ 2)
    (hright : 0 < C * hi + D - (A * hi - B) ^ 2) :
    0 < C * x + D - (A * x - B) ^ 2 := by
  by_cases heq : x = lo
  · simpa only [heq] using hleft
  have hx : 0 < x - lo := sub_pos.2 (lt_of_le_of_ne hlo (Ne.symm heq))
  have hid : (hi - lo) * (C * x + D - (A * x - B) ^ 2) =
      (hi - x) * (C * lo + D - (A * lo - B) ^ 2) +
      (x - lo) * (C * hi + D - (A * hi - B) ^ 2) +
        A ^ 2 * (hi - lo) * (x - lo) * (hi - x) := by ring
  have hp : 0 < (hi - lo) * (C * x + D - (A * x - B) ^ 2) := by
    rw [hid]
    have h₁ := mul_nonneg (sub_nonneg.2 hhi) hleft.le
    have h₂ := mul_pos hx hright
    have h₃ := mul_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg A) (sub_pos.2 hlohi).le) hx.le) (sub_nonneg.2 hhi)
    linarith only [h₁, h₂, h₃]
  exact pos_of_mul_pos_right hp (sub_pos.2 hlohi).le

private theorem singleCap_upper {R L X κ U : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (hR : 7 / 19 ≤ R) (hRU : R ≤ U) (hU : 7 / 19 < U)
    (hquad : X * L ^ 2 + X * (R + 3 / 64) * L + 7 / 64 * (R - 7 / 64) ≤
      (R - 2 * (7 / 64)) * L)
    (hleft : 0 < 4 * κ * (7 / 64) ^ 2 * (7 / 19 - 7 / 64) -
      (7 / 19 - 2 * (7 / 64) - κ * (7 / 64) * (7 / 19 + 3 / 64)) ^ 2)
    (hright : 0 < 4 * κ * (7 / 64) ^ 2 * (U - 7 / 64) -
      (U - 2 * (7 / 64) - κ * (7 / 64) * (U + 3 / 64)) ^ 2) : X < κ * (7 / 64) := by
  have hdisc : 0 < 4 * κ * (7 / 64) ^ 2 * (R - 7 / 64) -
      (R - 2 * (7 / 64) - κ * (7 / 64) * (R + 3 / 64)) ^ 2 := by
    have h := segment_quadratic_pos (A := 1 - κ * (7 / 64))
      (B := 2 * (7 / 64) + κ * (7 / 64) * (3 / 64))
      (C := 4 * κ * (7 / 64) ^ 2) (D := -(4 * κ * (7 / 64) ^ 3)) hU hR hRU
      (by nlinarith only [hleft]) (by nlinarith only [hright])
    nlinarith only [h]
  by_contra hn
  have hX : κ * (7 / 64) ≤ X := le_of_not_gt hn
  have hcoef : 0 ≤ L ^ 2 + (R + 3 / 64) * L := by
    have : 0 ≤ R + 3 / 64 := by linarith only [hR]
    positivity
  have hq : κ * (7 / 64) * L ^ 2 -
      (R - 2 * (7 / 64) - κ * (7 / 64) * (R + 3 / 64)) * L + 7 / 64 * (R - 7 / 64) ≤ 0 := by
    nlinarith only [hquad, mul_le_mul_of_nonneg_right hX hcoef]
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 4 * κ * (7 / 64) by positivity) hq
  have hid : 4 * κ * (7 / 64) * (κ * (7 / 64) * L ^ 2 -
      (R - 2 * (7 / 64) - κ * (7 / 64) * (R + 3 / 64)) * L + 7 / 64 * (R - 7 / 64)) =
      (2 * κ * (7 / 64) * L - (R - 2 * (7 / 64) - κ * (7 / 64) * (R + 3 / 64))) ^ 2 +
      (4 * κ * (7 / 64) ^ 2 * (R - 7 / 64) -
        (R - 2 * (7 / 64) - κ * (7 / 64) * (R + 3 / 64)) ^ 2) := by ring
  rw [hid] at hnonpos
  nlinarith only [hnonpos, hdisc, sq_nonneg
    (2 * κ * (7 / 64) * L - (R - 2 * (7 / 64) - κ * (7 / 64) * (R + 3 / 64)))]

private def lowerNumerator (H κ d : ℝ) : ℝ :=
  (7 / 44 * (H - d) + 7 / 64) * d * (1 - κ * d) +
    ((1 - 7 / 44) * d - 7 / 64) * (H - d) * (1 - κ + κ * d)

private theorem singleCap_lower {p q d X H κ : ℝ} (hd : 0 < d) (hdH : d < H)
    (hq : 0 < q) (hpq : q < p)
    (hpos : 0 ≤ 1 - κ * d) (hneg : 1 - κ + κ * d ≤ 0)
    (hp : 7 / 44 * (H - d) + 7 / 64 ≤ p * (H - d))
    (hqu : q * d ≤ (1 - 7 / 44) * d - 7 / 64)
    (harea : 7 / 64 * (p + q) ≤ X * (q + d * (p - q)))
    (hN : 0 < lowerNumerator H κ d) : κ * (7 / 64) < X := by
  have hden : 0 < q + d * (p - q) := by positivity
  have hbound : lowerNumerator H κ d ≤
      (p * (1 - κ * d) + q * (1 - κ + κ * d)) * d * (H - d) := by
    have h₁ := mul_le_mul_of_nonneg_right hp (mul_nonneg hd.le hpos)
    have h₂ := mul_le_mul_of_nonpos_right hqu
      (mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hdH).le hneg)
    dsimp [lowerNumerator]
    nlinarith only [h₁, h₂]
  have hstrict : 0 < p * (1 - κ * d) + q * (1 - κ + κ * d) :=
    pos_of_mul_pos_left (pos_of_mul_pos_left (hN.trans_le hbound) (sub_pos.2 hdH).le) hd.le
  have hdiff : 0 < (X - κ * (7 / 64)) * (q + d * (p - q)) := by
    nlinarith only [harea, hstrict]
  have := pos_of_mul_pos_left hdiff hden.le
  linarith only [this]

private theorem lower_9_4 {d : ℝ} (hd : d ≤ 3 / 10) : 0 < lowerNumerator (9 / 20) (9 / 4) d := by
  let v := 3 / 10 - d
  have hv : 0 ≤ v := sub_nonneg.2 hd
  have hid : lowerNumerator (9 / 20) (9 / 4) d =
      (17280 * v ^ 3 + 2272 * v ^ 2 + 241 / 5 * v + 15 / 2) / 11264 := by
    dsimp [lowerNumerator, v]; ring
  rw [hid]; positivity

private theorem lower_12_5 {d : ℝ} (hd : d ≤ 1 / 4) : 0 < lowerNumerator (2 / 5) (12 / 5) d := by
  let v := 1 / 4 - d
  have hv : 0 ≤ v := sub_nonneg.2 hd
  have hid : lowerNumerator (2 / 5) (12 / 5) d =
      (14400 * v ^ 3 + 3920 * v ^ 2 + 233 * v + 43 / 4) / 8800 := by
    dsimp [lowerNumerator, v]; ring
  rw [hid]; positivity

private theorem lower_13_5 {d : ℝ} (hd : d ≤ 1 / 5) : 0 < lowerNumerator (7 / 20) (13 / 5) d := by
  let v := 1 / 5 - d
  have hv : 0 ≤ v := sub_nonneg.2 hd
  have hid : lowerNumerator (7 / 20) (13 / 5) d =
      (124800 * v ^ 3 + 52320 * v ^ 2 + 4955 * v + 1149 / 5) / 70400 := by
    dsimp [lowerNumerator, v]; ring
  rw [hid]; positivity



/-- The single-corner-cap area inequalities contradict the side budgets. -/
theorem single_corner_cap_false {a b c d e f g h x y : ℝ}
    (H : BoundaryBounds a b c d e f g h x y)
    (oHD : 7 / 64 ≤ sarea (0, h) (1, d) (x, y))
    (oEA : 7 / 64 ≤ sarea (1, e) (0, a) (x, y))
    (oEB : 7 / 64 ≤ sarea (1, e) (b, 0) (x, y))
    (oCD : 7 / 64 ≤ sarea (c, 0) (1, d) (x, y))
    (oCF : 7 / 64 ≤ sarea (c, 0) (f, 1) (x, y))
    (oDG : 7 / 64 ≤ sarea (1, d) (g, 1) (x, y)) (hcg : g < c) : False := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, hd, hde, he, hg, hgf, hf⟩ := H.hA
  let L := h - a
  let B := c - b
  let R := e - d
  let T := f - g
  let X := 1 - x
  have hL : 0 < L := sub_pos.2 hah
  have hB : 0 < B := sub_pos.2 hbc
  have hR : 0 < R := sub_pos.2 hde
  have hT : 0 < T := sub_pos.2 hgf
  have hX : 0 < X := sub_pos.2 H.hx1
  obtain ⟨u, huL⟩ : ∃ u : ℝ, u * L = 7 / 64 :=
    ⟨(7 / 64) / L, div_mul_cancel₀ _ hL.ne'⟩
  obtain ⟨v, hvR⟩ : ∃ v : ℝ, v * R = 7 / 64 :=
    ⟨(7 / 64) / R, div_mul_cancel₀ _ hR.ne'⟩
  obtain ⟨w, hwB⟩ : ∃ w : ℝ, w * B = 7 / 64 :=
    ⟨(7 / 64) / B, div_mul_cancel₀ _ hB.ne'⟩
  have hu : 0 < u := pos_of_mul_pos_left (by rw [huL]; norm_num) hL.le
  have hv : 0 < v := pos_of_mul_pos_left (by rw [hvR]; norm_num) hR.le
  have hw : 0 < w := pos_of_mul_pos_left (by rw [hwB]; norm_num) hB.le
  have hbu : u ≤ b := le_of_mul_le_mul_right (by rw [huL]; exact H.t1) hL
  have hvc : v ≤ 1 - c := le_of_mul_le_mul_right (by rw [hvR]; exact H.t4) hR
  have hvf : v ≤ 1 - f := le_of_mul_le_mul_right (by rw [hvR]; exact H.t5) hR
  have hwa : w ≤ a := le_of_mul_le_mul_right (by rw [hwB]; exact H.t2) hB
  have hwd : w ≤ d := le_of_mul_le_mul_right (by rw [hwB]; exact H.t3) hB
  have hum : 7 / 44 ≤ u := by
    nlinarith only [huL, mul_le_mul_of_nonneg_left H.gL hu.le]
  have hvm : 7 / 44 ≤ v := by
    nlinarith only [hvR, mul_le_mul_of_nonneg_left H.gR hv.le]
  have hwm : 7 / 44 ≤ w := by
    nlinarith only [hwB, mul_le_mul_of_nonneg_left H.gB hw.le]
  have hem : 7 / 44 ≤ 1 - e := by
    nlinarith only [H.t6, mul_le_mul_of_nonneg_left H.gT (sub_pos.2 he).le]
  simp only [sarea] at oHD oEA oEB oCD oCF oDG
  have hwed : L * X + 2 * (7 / 64) ≤ R * x := by
    dsimp [L, X, R]; nlinarith only [oEA, oHD]
  have hXlow : v + 7 / 64 ≤ X := by
    dsimp [X]
    nlinarith only [oCF, mul_nonneg (sub_nonneg.2 hvc) (sub_pos.2 H.hy1).le,
      mul_nonneg (sub_nonneg.2 hvf) H.hy0.le]
  have hRlow : 7 / 19 ≤ R := by
    have h₁ := mul_le_mul_of_nonneg_left hXlow hR.le
    dsimp [X] at hwed h₁
    nlinarith only [hwed, h₁, hvR, mul_nonneg hL.le (sub_pos.2 H.hx1).le]
  have hdhalf : d < 1 / 2 := by dsimp [R] at hRlow; linarith only [hem, hRlow]
  -- Eliminate y between the two cap areas, then use a,d ≥ w.
  have hraw : X * (R + (1 - b) * L + w) ≤ (1 - b) * (R - 7 / 64) - 7 / 64 := by
    have h₁ := mul_le_mul_of_nonneg_left oHD (show 0 ≤ 1 - b by linarith only [hb, hbc, hc])
    have h₂ := mul_nonneg (sub_nonneg.2 hwa) (mul_nonneg hX.le
      (show 0 ≤ 1 - b by linarith only [hb, hbc, hc]))
    have h₃ := mul_nonneg (sub_nonneg.2 hwd) (mul_nonneg hX.le hb.le)
    dsimp [X, R, L] at *
    nlinarith only [oEB, h₁, h₂, h₃]
  have hcoef : 0 < R - 7 / 64 - L * X := by
    by_contra hn
    have h₁ := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 1 - b by linarith only [hb, hbc, hc]) (le_of_not_gt hn)
    have h₂ := mul_pos hX (add_pos hR hw)
    nlinarith only [hraw, h₁, h₂]
  have hrelax : X * (R + L - 7 / 64 + w) + u * (R - 7 / 64) ≤ R - 2 * (7 / 64) := by
    have h₁ := mul_le_mul_of_nonneg_right hbu hcoef.le
    have heq := congrArg (· * X) huL
    nlinarith only [hraw, h₁, heq]
  have hquad : X * L ^ 2 + X * (R + 3 / 64) * L + 7 / 64 * (R - 7 / 64) ≤
      (R - 2 * (7 / 64)) * L := by
    have h₁ := mul_le_mul_of_nonneg_right hrelax hL.le
    have heq := congrArg (· * (R - 7 / 64)) huL
    have h₂ := mul_nonneg (show 0 ≤ w - 7 / 64 - 3 / 64 by linarith only [hwm])
      (mul_nonneg hX.le hL.le)
    nlinarith only [h₁, heq, h₂]
  let p := 1 - g
  let q := 1 - c
  have hq : 0 < q := sub_pos.2 hc
  have hpq : q ≤ p := by dsimp [p, q]; linarith only [hcg]
  have harea : 7 / 64 * (p + q) ≤ X * (q + d * (p - q)) := by
    have h₁ := mul_le_mul_of_nonneg_left oCD (show 0 ≤ p by dsimp [p]; linarith only [hg, hgf, hf])
    have h₂ := mul_le_mul_of_nonneg_left oDG hq.le
    dsimp [p, q, X] at *
    nlinarith only [h₁, h₂]
  have hden : 0 < q + d * (p - q) := add_pos_of_pos_of_nonneg hq
    (mul_nonneg hd.le (sub_nonneg.2 hpq))
  have htwos : 2 * (7 / 64) ≤ X := by
    have hdiff : 0 ≤ (p + q) - 2 * (q + d * (p - q)) := by
      have := mul_nonneg (sub_nonneg.2 hpq) (show 0 ≤ 1 - 2 * d by linarith only [hdhalf])
      nlinarith only [this]
    have h₂ : 2 * (7 / 64) * (q + d * (p - q)) ≤ X * (q + d * (p - q)) := by
      nlinarith only [harea, hdiff]
    exact le_of_mul_le_mul_right h₂ hden
  have hneq : q < p := by dsimp [p, q]; linarith only [hcg]
  have lower_bounds {J : ℝ} (hRJ : 1 - J ≤ R) (hdJ : d < J) :
      7 / 44 * (J - d) + 7 / 64 ≤ p * (J - d) ∧
        q * d ≤ (1 - 7 / 44) * d - 7 / 64 := by
    have hJ : 0 < J - d := sub_pos.2 hdJ
    have h₂ := mul_nonneg (show 0 ≤ J - d - (1 - e) by dsimp [R] at hRJ; linarith only [hRJ]) hT.le
    have h₃ := mul_nonneg (sub_nonneg.2 hvf) hJ.le
    have h₄ := mul_nonneg (show 0 ≤ v - 7 / 44 by linarith only [hvm]) hJ.le
    have hp : 7 / 44 * (J - d) + 7 / 64 ≤ p * (J - d) := by
      dsimp [p, T] at *
      nlinarith only [H.t6, h₂, h₃, h₄]
    have hqbound : q * d ≤ (1 - 7 / 44) * d - 7 / 64 := by
      have h₅ := mul_nonneg (show 0 ≤ b - 7 / 44 by linarith only [hbu, hum]) hd.le
      dsimp [q]
      nlinarith only [H.t3, h₅]
    exact ⟨hp, hqbound⟩
  by_cases h₀ : R ≤ 11 / 20
  · have hup := singleCap_upper (κ := 2) hL (by norm_num) hRlow h₀ (by norm_num) hquad
      (by norm_num) (by norm_num)
    linarith only [hup, htwos]
  have hR₀ : 11 / 20 ≤ R := le_of_lt (lt_of_not_ge h₀)
  by_cases h₁ : R ≤ 3 / 5
  · have hdD : d ≤ 3 / 10 := by dsimp [R] at hR₀; linarith only [hR₀, hem]
    have hdJ : d < 9 / 20 := by linarith only [hdD]
    obtain ⟨hp, hqbound⟩ := lower_bounds (J := 9 / 20) (by linarith only [hR₀]) hdJ
    have hlo := singleCap_lower (κ := 9 / 4) hd hdJ hq hneq
      (by linarith only [hdD]) (by linarith only [hdD]) hp hqbound harea (lower_9_4 hdD)
    have hup := singleCap_upper (κ := 9 / 4) hL (by norm_num) hRlow h₁ (by norm_num) hquad
      (by norm_num) (by norm_num)
    linarith only [hlo, hup]
  have hR₁ : 3 / 5 ≤ R := le_of_lt (lt_of_not_ge h₁)
  by_cases h₂ : R ≤ 13 / 20
  · have hdD : d ≤ 1 / 4 := by dsimp [R] at hR₁; linarith only [hR₁, hem]
    have hdJ : d < 2 / 5 := by linarith only [hdD]
    obtain ⟨hp, hqbound⟩ := lower_bounds (J := 2 / 5) (by linarith only [hR₁]) hdJ
    have hlo := singleCap_lower (κ := 12 / 5) hd hdJ hq hneq
      (by linarith only [hdD]) (by linarith only [hdD]) hp hqbound harea (lower_12_5 hdD)
    have hup := singleCap_upper (κ := 12 / 5) hL (by norm_num) hRlow h₂ (by norm_num) hquad
      (by norm_num) (by norm_num)
    linarith only [hlo, hup]
  have hR₂ : 13 / 20 ≤ R := le_of_lt (lt_of_not_ge h₂)
  have hdD : d ≤ 1 / 5 := by dsimp [R] at hR₂; linarith only [hR₂, hem]
  have hdJ : d < 7 / 20 := by linarith only [hdD]
  obtain ⟨hp, hqbound⟩ := lower_bounds (J := 7 / 20) (by linarith only [hR₂]) hdJ
  have hlo := singleCap_lower (κ := 13 / 5) hd hdJ hq hneq
    (by linarith only [hdD]) (by linarith only [hdD]) hp hqbound harea (lower_13_5 hdD)
  have hup := singleCap_upper (κ := 13 / 5) hL (by norm_num) hRlow H.gR (by norm_num) hquad
    (by norm_num) (by norm_num)
  linarith only [hlo, hup]

end Heilbronn.Nine.EightBoundary
