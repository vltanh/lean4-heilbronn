module

public import Heilbronn.Nine.Hulls.QuadrilateralHull

/-!
# Spread of two points in opposite diagonal sectors

Sections 1–3 of `n10/hand/QUADRILATERAL_SPREAD.md`. In diagonal
coordinates, the hull vertices are `(-a,0),(0,-b),(c,0),(0,d)`.
The interior points have coordinates `(-p,q),(r,-w)`. The variables
`L = a - p` and `R = c - r` measure the two gaps on the horizontal
diagonal. These inequalities bound their sum from below.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.QuadrilateralSpread

/-- The clearance inequalities in the normalized diagonal frame. -/
structure Clearance (a b c d L R q w t : ℝ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  d_pos : 0 < d
  horizontal : a + c = 1
  vertical : b + d = 1
  L_pos : 0 < L
  R_pos : 0 < R
  L_le : L ≤ a - t
  R_le : R ≤ c - t
  q_le : t ≤ q
  w_le : t ≤ w
  leftCorner : t ≤ d * L - a * q
  rightCorner : t ≤ b * R - c * w
  rightTriangle : t ≤ R * q + (1 - L) * w
  leftTriangle : t ≤ L * w + (1 - R) * q

private theorem Clearance.leftProduct {a b c d L R q w t : ℝ}
    (h : Clearance a b c d L R q w t) : (1 + a) * t ≤ d * L := by
  nlinarith only [h.leftCorner, mul_le_mul_of_nonneg_left h.q_le h.a_pos.le]

private theorem Clearance.rightProduct {a b c d L R q w t : ℝ}
    (h : Clearance a b c d L R q w t) : (1 + c) * t ≤ b * R := by
  nlinarith only [h.rightCorner, mul_le_mul_of_nonneg_left h.w_le h.c_pos.le]

/-- The bound valid at every positive clearance. -/
theorem Clearance.spread_universal {a b c d L R q w t : ℝ}
    (ht : 0 < t) (h : Clearance a b c d L R q w t) :
    (3 + 2 * Real.sqrt 2) * t ≤ L + R := by
  have h₁ := h.leftProduct
  have h₂ := h.rightProduct
  have hsum : 3 * t ≤ d * L + b * R := by
    nlinarith only [h₁, h₂, congrArg (· * t) h.horizontal]
  have hprod : 2 * t^2 ≤ (d * L) * (b * R) := by
    have e := mul_le_mul h₁ h₂ (mul_nonneg (by linarith [h.c_pos]) ht.le)
      (mul_pos h.d_pos h.L_pos).le
    have hprod := mul_nonneg (mul_nonneg h.a_pos.le h.c_pos.le) (sq_nonneg t)
    nlinarith only [e, hprod, congrArg (· * t^2) h.horizontal]
  have hcross : Real.sqrt 2 * t ≤ Real.sqrt ((b * L) * (d * R)) := by
    rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) ht.le)]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hprod, show (d * L) * (b * R) = (b * L) * (d * R) by ring]
  have hmean : 2 * Real.sqrt ((b * L) * (d * R)) ≤ b * L + d * R := by
    have hb := (mul_pos h.b_pos h.L_pos).le
    have hd := (mul_pos h.d_pos h.R_pos).le
    rw [Real.sqrt_mul hb]
    have hq := sq_nonneg (Real.sqrt (b * L) - Real.sqrt (d * R))
    nlinarith only [hq, Real.sq_sqrt hb, Real.sq_sqrt hd]
  nlinarith only [hsum, hmean, hcross, congrArg ((L + R) * ·) h.vertical]

private def spreadPolynomial (z t : ℝ) : ℝ :=
  z^3 - 2 * z^2 * t - 10 * z * t^2 + 6 * z * t - z + 6 * t^2

private theorem spreadPolynomial_nonneg {z t : ℝ} (ht : 1 / 11 ≤ t) (ht' : t < 1 / 8)
    (hz : 0 ≤ z) (hz' : z ≤ (1 - 8 * t) / 3) : 0 ≤ spreadPolynomial z t := by
  let h := (1 - 8 * t) / 3
  have h₀ : 0 ≤ h := by dsimp [h]; linarith
  have h₁ : h ≤ 1 / 11 := by dsimp [h]; linarith
  have hz₁ : z ≤ 1 / 11 := hz'.trans h₁
  have hh : h^2 ≤ (1 / 11)^2 := by gcongr
  have hzz : z^2 ≤ (1 / 11)^2 := by gcongr
  have hhz : h * z ≤ (1 / 11)^2 := by
    nlinarith only [mul_le_mul h₁ hz₁ hz (show (0 : ℝ) ≤ 1 / 11 by norm_num)]
  have hc : 0 ≤ 1 - 6 * t + 10 * t^2 + 2 * t * (h + z) - (h^2 + h * z + z^2) := by
    nlinarith only [hh, hzz, hhz, ht', sq_nonneg t,
      mul_nonneg (show 0 ≤ t by linarith) (add_nonneg h₀ hz)]
  have hdiff : spreadPolynomial z t - spreadPolynomial h t =
      (h - z) * (1 - 6 * t + 10 * t^2 + 2 * t * (h + z) - (h^2 + h * z + z^2)) := by
    unfold spreadPolynomial
    ring
  have he : spreadPolynomial h t = 8 * (t + 1) * (1 - 2 * t) * (11 * t - 1) / 27 := by
    unfold spreadPolynomial h
    ring
  have he₀ : 0 ≤ spreadPolynomial h t := by
    rw [he]
    have : 0 ≤ 11 * t - 1 := by linarith
    have : 0 ≤ 1 - 2 * t := by linarith
    have : 0 ≤ t + 1 := by linarith
    positivity
  have hd := mul_nonneg (sub_nonneg.mpr (show z ≤ h from hz')) hc
  linarith only [hdiff, he₀, hd]

private theorem ordered_spread {a b c d L R q w t : ℝ}
    (ht : 1 / 11 ≤ t) (hbd : b ≤ d) (h : Clearance a b c d L R q w t) :
    6 * t ≤ L + R := by
  have ht₀ : 0 < t := by linarith
  by_contra! hs
  have hL := h.leftProduct
  have hR := h.rightProduct
  have hbracket : (1 + a) / d + (1 + c) / b < 6 := by
    have e₁ := (div_le_iff₀ h.d_pos).2 (show t * (1 + a) ≤ L * d by linarith only [hL])
    have e₂ := (div_le_iff₀ h.b_pos).2 (show t * (1 + c) ≤ R * b by linarith only [hR])
    have e : t * ((1 + a) / d + (1 + c) / b) < t * 6 := by
      rw [mul_add, ← mul_div_assoc, ← mul_div_assoc]
      exact (add_le_add e₁ e₂).trans_lt (show L + R < t * 6 by linarith only [hs])
    exact lt_of_mul_lt_mul_left e ht₀.le
  have hcross : (1 + a) * b + (1 + c) * d < 6 * (d * b) := by
    have he := mul_lt_mul_of_pos_right hbracket (mul_pos h.d_pos h.b_pos)
    have eq : ((1 + a) / d + (1 + c) / b) * (d * b) =
        (1 + a) * b + (1 + c) * d := by field_simp [h.b_pos.ne', h.d_pos.ne']
    rwa [eq] at he
  let z := 1 - 2 * b
  have hcross' : z * (c - 3 * b + 1) < 0 := by
    have e : (1 + a) * b + (1 + c) * d - 6 * (d * b) =
        z * (c - 3 * b + 1) := by
      rw [show a = 1 - c by linarith [h.horizontal], show d = 1 - b by linarith [h.vertical]]
      unfold z
      ring
    linarith only [e, hcross]
  have hz₀ : 0 ≤ z := by dsimp [z]; linarith [h.vertical]
  have hc : c < 3 * b - 1 := by
    have := neg_of_mul_neg_right hcross' hz₀
    linarith
  have hz : 0 < z := pos_of_mul_neg_left hcross' (by linarith only [hc])
  have hc₁ : c < 1 / 2 := by dsimp [z] at hz; linarith
  have ha : 1 / 2 < a := by linarith [h.horizontal]
  have hcProd : t * (1 + b) ≤ c * (b - t) := by
    nlinarith only [hR, mul_le_mul_of_nonneg_left h.R_le h.b_pos.le]
  have hbt : 0 < b - t := pos_of_mul_pos_right
    ((mul_pos ht₀ (by linarith [h.b_pos] : 0 < 1 + b)).trans_le hcProd) h.c_pos.le
  have hb₀ : (1 + 4 * t) / 3 < b := by
    have he := hcProd.trans_lt (mul_lt_mul_of_pos_right hc hbt)
    have he' : 0 < b * (3 * b - 1 - 4 * t) := by linarith only [he]
    have := pos_of_mul_pos_right he' h.b_pos.le
    linarith
  have hz' : z < (1 - 8 * t) / 3 := by dsimp [z]; linarith
  have ht' : t < 1 / 8 := by linarith
  let ε := q - t
  let η := w - t
  have hε : 0 ≤ ε := sub_nonneg.mpr h.q_le
  have hη : 0 ≤ η := sub_nonneg.mpr h.w_le
  have hS : 2 * a * ε + 2 * c * η - z * (L - R) ≤ L + R - 6 * t := by
    have hleft := h.leftCorner
    have hright := h.rightCorner
    rw [show d = 1 - b by linarith [h.vertical]] at hleft
    rw [show a = 1 - c by linarith [h.horizontal]] at hleft
    rw [show a = 1 - c by linarith [h.horizontal]]
    dsimp [ε, η, z]
    linarith only [hleft, hright]
  have hcone : t * (L - R) ≤ R * ε + (1 - L) * η := by
    dsimp [ε, η]
    linarith only [h.rightTriangle]
  have haCoef : 0 ≤ 2 * a * t - z * R := by
    have hRa : R < 1 / 2 := by linarith [h.R_le]
    have e₁ := mul_lt_mul_of_pos_right ha ht₀
    have e₂ := mul_lt_mul_of_pos_left hRa hz
    linarith only [e₁, e₂, hz', ht]
  have hcCoef : 0 ≤ 2 * c * t - z * (1 - L) := by
    have hdpos : 0 < 1 + z := by linarith
    have hbpos : 0 < 1 - z - 2 * t := by dsimp [z]; linarith
    have hLmul : t * (2 - c) ≤ ((1 + z) / 2) * L := by
      rw [show (1 + z) / 2 = d by dsimp [z]; linarith [h.vertical],
        show 2 - c = 1 + a by linarith [h.horizontal]]
      linarith only [hL]
    have hCmul : t * (3 - z) ≤ c * (1 - z - 2 * t) := by
      dsimp [z]
      linarith only [hcProd]
    have hpoly := spreadPolynomial_nonneg ht ht' hz.le hz'.le
    have hNUM : 0 ≤ (2 * t * (c + 2 * z) - z * (1 + z)) * (1 - z - 2 * t) := by
      have hm := mul_le_mul_of_nonneg_left hCmul (show 0 ≤ 2 * t by positivity)
      unfold spreadPolynomial at hpoly
      linarith only [hm, hpoly]
    have hN := nonneg_of_mul_nonneg_left hNUM hbpos
    apply nonneg_of_mul_nonneg_left _ hdpos
    have hL' := mul_le_mul_of_nonneg_left hLmul (show 0 ≤ 2 * z by positivity)
    linarith only [hN, hL']
  have hSc := mul_le_mul_of_nonneg_left hS ht₀.le
  have hconc := mul_le_mul_of_nonneg_left hcone hz.le
  have hA := mul_nonneg haCoef hε
  have hC := mul_nonneg hcCoef hη
  have hneg := mul_neg_of_pos_of_neg ht₀ (sub_neg.mpr hs)
  linarith only [hSc, hconc, hA, hC, hneg]

/-- The sharp spread bound at normalized clearance at least `1/11`. -/
theorem Clearance.spread {a b c d L R q w t : ℝ}
    (ht : 1 / 11 ≤ t) (h : Clearance a b c d L R q w t) :
    6 * t ≤ L + R := by
  rcases le_total b d with hbd | hdb
  · exact ordered_spread ht hbd h
  · have h' : Clearance c d a b R L w q t :=
      ⟨h.c_pos, h.d_pos, h.a_pos, h.b_pos, by linarith [h.horizontal],
       by linarith [h.vertical], h.R_pos, h.L_pos, h.R_le, h.L_le, h.w_le, h.q_le,
       h.rightCorner, h.leftCorner, h.leftTriangle, h.rightTriangle⟩
    simpa only [add_comm R L] using ordered_spread ht hdb h'

open Heilbronn.Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

/-- The affine coordinates given by the two oriented diagonals. -/
def diagonalMap (A B C D X : Point) : Point :=
  let W := 2 * quadArea A B C D
  (-sarea B D X / W, sarea A C X / W)

/-- The diagonal coordinate normalization scales signed areas by the inverse of the doubled
quadrilateral area. -/
theorem diagonalMap_sarea {A B C D : Point} (hq : ConvexQuad A B C D) (X Y Z : Point) :
    sarea (diagonalMap A B C D X) (diagonalMap A B C D Y) (diagonalMap A B C D Z) =
      sarea X Y Z / (2 * quadArea A B C D) := by
  let W := 2 * quadArea A B C D
  have hW : 0 < W := mul_pos (by norm_num) hq.quadArea_pos
  have hWdet : W = (C.1 - A.1) * (D.2 - B.2) - (C.2 - A.2) * (D.1 - B.1) := by
    dsimp [W, quadArea, sarea]
    ring
  let α := (D.2 - B.2) / W
  let β := -(D.1 - B.1) / W
  let γ := -(C.2 - A.2) / W
  let δ := (C.1 - A.1) / W
  let ε := ((D.1 - B.1) * B.2 - (D.2 - B.2) * B.1) / W
  let ζ := ((C.2 - A.2) * A.1 - (C.1 - A.1) * A.2) / W
  have heq : diagonalMap A B C D = affineMap α β γ δ ε ζ := by
    funext P
    apply Prod.ext <;> dsimp [diagonalMap, W, affineMap, α, β, γ, δ, ε, ζ, sarea] <;> ring
  have hdet : α * δ - β * γ = 1 / W := by
    dsimp [α, β, γ, δ]
    field_simp [hW.ne']
    linarith only [hWdet]
  rw [heq, sarea_affineMap, hdet]
  change 1 / W * sarea X Y Z = sarea X Y Z / W
  ring

/-- Horizontal diagonal spread, transported back to the given quadrilateral.
The two points occupy the sectors adjacent to `DA` and `BC`, respectively.
The spread numerator is the difference of the OP determinants at `D`
and `B`. -/
theorem diagonal_spread {A B C D O P : Point} {s : ℝ}
    (hs : 0 < s) (hq : ConvexQuad A B C D)
    (hO : InQuad O A B C D) (hP : InQuad P A B C D)
    (xo : 0 < sarea B D O) (yo : 0 < sarea A C O)
    (xp : sarea B D P < 0) (yp : sarea A C P < 0)
    (hmin : s / 2 ≤ minTriangleArea ![A, B, C, D, O, P]) :
    let W := 2 * quadArea A B C D
    let gap := sarea D O P - sarea B O P
    (3 + 2 * Real.sqrt 2) * s + gap ≤ W ∧
      (1 / 11 ≤ s / W → 6 * s + gap ≤ W) := by
  dsimp only
  let W := 2 * quadArea A B C D
  have hW : 0 < W := mul_pos (by norm_num) hq.quadArea_pos
  let F := diagonalMap A B C D
  have hF (X Y Z : Point) : sarea (F X) (F Y) (F Z) = sarea X Y Z / W :=
    diagonalMap_sarea hq X Y Z
  let a := sarea B D A / W
  let b := -sarea A C B / W
  let c := -sarea B D C / W
  let d := sarea A C D / W
  let p := sarea B D O / W
  let q := sarea A C O / W
  let r := -sarea B D P / W
  let w := -sarea A C P / W
  let t := s / W
  have ht : 0 < t := div_pos hs hW
  have hA : F A = (-a, 0) := by
    simp only [F, diagonalMap, W, a, neg_div, sarea_self₁₃, zero_div]
  have hB : F B = (0, -b) := by
    simp only [F, diagonalMap, W, b, sarea_self₁₃, neg_zero, zero_div, neg_div, neg_neg]
  have hC : F C = (c, 0) := by simp only [F, diagonalMap, W, c, sarea_self₂₃, zero_div]
  have hD : F D = (0, d) := by
    simp only [F, diagonalMap, W, d, sarea_self₂₃, neg_zero, zero_div]
  have hO' : F O = (-p, q) := by simp only [F, diagonalMap, W, p, q, neg_div]
  have hP' : F P = (r, -w) := by simp only [F, diagonalMap, W, r, w, neg_div, neg_neg]
  have ha : 0 < a := div_pos (by simpa only [sarea_cycle B D A, sarea_cycle D A B] using hq.2.2.2) hW
  have hb : 0 < b := div_pos (by rw [sarea_swap₂₃]; simpa only [neg_neg] using hq.1) hW
  have hc : 0 < c := div_pos (by rw [sarea_swap₂₃]; simpa only [neg_neg] using hq.2.1) hW
  have hd : 0 < d := div_pos (by simpa only [sarea_cycle A C D] using hq.2.2.1) hW
  have hac : a + c = 1 := by
    dsimp [a, c]
    rw [← add_div, div_eq_iff hW.ne']
    dsimp [W, quadArea, sarea]
    ring
  have hbd : b + d = 1 := by
    dsimp [b, d]
    rw [← add_div, div_eq_iff hW.ne']
    dsimp [W, quadArea, sarea]
    ring
  have hclear {i j k : Fin 6} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      t ≤ |sarea (F (![A, B, C, D, O, P] i)) (F (![A, B, C, D, O, P] j))
        (F (![A, B, C, D, O, P] k))| := by
    rw [hF, abs_div, abs_of_pos hW, div_le_div_iff_of_pos_right hW]
    have hz := two_le_abs (area_of_le_min hmin i j k hij hjk hik)
    linarith only [hz]
  have hp : 0 < p := div_pos xo hW
  have hq₀ : 0 < q := div_pos yo hW
  have hr : 0 < r := div_pos (neg_pos.mpr xp) hW
  have hw : 0 < w := div_pos (neg_pos.mpr yp) hW
  have diag_BD {x y : ℝ} : sarea (0, -b) (0, d) (x, y) = -x := by
    dsimp [sarea]
    rw [show d = 1 - b by linarith only [hbd]]
    ring
  have diag_AC {x y : ℝ} : sarea (-a, 0) (c, 0) (x, y) = y := by
    dsimp [sarea]
    rw [show c = 1 - a by linarith only [hac]]
    ring
  have hpt : t ≤ p := by
    have h := hclear (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide)
    change t ≤ |sarea (F B) (F D) (F O)| at h
    simpa only [hB, hD, hO', diag_BD, neg_neg, abs_of_pos hp] using h
  have hrt : t ≤ r := by
    have h := hclear (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)
    change t ≤ |sarea (F B) (F D) (F P)| at h
    simpa only [hB, hD, hP', diag_BD, abs_neg, abs_of_pos hr] using h
  have hqt : t ≤ q := by
    have h := hclear (i := 0) (j := 2) (k := 4) (by decide) (by decide) (by decide)
    change t ≤ |sarea (F A) (F C) (F O)| at h
    simpa only [hA, hC, hO', diag_AC, abs_of_pos hq₀] using h
  have hwt : t ≤ w := by
    have h := hclear (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
    change t ≤ |sarea (F A) (F C) (F P)| at h
    simpa only [hA, hC, hP', diag_AC, abs_neg, abs_of_pos hw] using h
  let L := a - p
  let R := c - r
  have hDL : sarea (F D) (F A) (F O) = d * L - a * q := by
    rw [hD, hA, hO']
    dsimp [sarea, L]
    ring
  have hCR : sarea (F B) (F C) (F P) = b * R - c * w := by
    rw [hB, hC, hP']
    dsimp [sarea, R]
    ring
  have hDL' : t ≤ d * L - a * q := by
    have h := hclear (i := 3) (j := 0) (k := 4) (by decide) (by decide) (by decide)
    change t ≤ |sarea (F D) (F A) (F O)| at h
    rw [abs_of_pos (by rw [hF]; exact div_pos hO.2.2.2 hW), hDL] at h
    exact h
  have hCR' : t ≤ b * R - c * w := by
    have h := hclear (i := 1) (j := 2) (k := 5) (by decide) (by decide) (by decide)
    change t ≤ |sarea (F B) (F C) (F P)| at h
    rw [abs_of_pos (by rw [hF]; exact div_pos hP.2.1 hW), hCR] at h
    exact h
  have hL : 0 < L := pos_of_mul_pos_right (by nlinarith only [hDL', ht, mul_pos ha hq₀]) hd.le
  have hR : 0 < R := pos_of_mul_pos_right (by nlinarith only [hCR', ht, mul_pos hc hw]) hb.le
  have hL₁ : L < 1 := by dsimp [L]; linarith only [hac, hc, hp]
  have hR₁ : R < 1 := by dsimp [R]; linarith only [hac, ha, hr]
  have hCOP : t ≤ R * q + (1 - L) * w := by
    have hh := hclear (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)
    change t ≤ |sarea (F C) (F O) (F P)| at hh
    rw [hC, hO', hP', show sarea (c, 0) (-p, q) (r, -w) = R * q + (1 - L) * w by
      dsimp [sarea, L, R]
      rw [show c = 1 - a by linarith only [hac]]
      ring, abs_of_pos (add_pos (mul_pos hR hq₀) (mul_pos (sub_pos.mpr hL₁) hw))] at hh
    exact hh
  have hAPO : t ≤ L * w + (1 - R) * q := by
    have hh := hclear (i := 0) (j := 5) (k := 4) (by decide) (by decide) (by decide)
    change t ≤ |sarea (F A) (F P) (F O)| at hh
    rw [hA, hO', hP', show sarea (-a, 0) (r, -w) (-p, q) = L * w + (1 - R) * q by
      dsimp [sarea, L, R]
      rw [show a = 1 - c by linarith only [hac]]
      ring, abs_of_pos (add_pos (mul_pos hL hw) (mul_pos (sub_pos.mpr hR₁) hq₀))] at hh
    exact hh
  have H : Clearance a b c d L R q w t :=
    ⟨ha, hb, hc, hd, hac, hbd, hL, hR,
      sub_le_sub_left hpt _, sub_le_sub_left hrt _, hqt, hwt, hDL', hCR', hCOP, hAPO⟩
  have hgap : (L + R) * W = W - (sarea D O P - sarea B O P) := by
    have hid : sarea B D O - sarea B D P = sarea D O P - sarea B O P := by
      unfold sarea
      ring
    have hpr : (p + r) * W = sarea B D O - sarea B D P := by
      dsimp [p, r]
      rw [← add_div, div_mul_cancel₀ _ hW.ne']
      ring
    have hLR : L + R = 1 - (p + r) := by dsimp [L, R]; linarith only [hac]
    rw [hLR, sub_mul, one_mul, hpr, hid]
  have transport {k : ℝ} (h : k * t ≤ L + R) :
      k * s + (sarea D O P - sarea B O P) ≤ W := by
    have hh := mul_le_mul_of_nonneg_right h hW.le
    rw [hgap, mul_assoc, show t * W = s from div_mul_cancel₀ _ hW.ne'] at hh
    linarith only [hh]
  exact ⟨transport (H.spread_universal ht), fun hh => transport (H.spread hh)⟩

/-- The bound for either orientation on the two separated sectors.
The quadrilateral is kept in cyclic order and the spread is unsigned. -/
theorem abs_diagonal_spread {A B C D O P : Point} {s : ℝ}
    (hs : 0 < s) (hq : ConvexQuad A B C D)
    (hO : InQuad O A B C D) (hP : InQuad P A B C D)
    (hx : sarea B D O * sarea B D P < 0) (hy : sarea A C O * sarea A C P < 0)
    (hmin : s / 2 ≤ minTriangleArea ![A, B, C, D, O, P]) :
    let W := 2 * quadArea A B C D
    let gap := |sarea D O P - sarea B O P|
    (3 + 2 * Real.sqrt 2) * s + gap ≤ W ∧
      (1 / 11 ≤ s / W → 6 * s + gap ≤ W) := by
  dsimp only
  have orient {Y Z : Point}
      (hY : InQuad Y A B C D) (hZ : InQuad Z A B C D)
      (hYx : 0 < sarea B D Y) (hZx : sarea B D Z < 0)
      (hYy : sarea A C Y * sarea A C Z < 0)
      (hclear : s / 2 ≤ minTriangleArea ![A, B, C, D, Y, Z]) :
      (3 + 2 * Real.sqrt 2) * s + |sarea D Y Z - sarea B Y Z| ≤ 2 * quadArea A B C D ∧
        (1 / 11 ≤ s / (2 * quadArea A B C D) →
          6 * s + |sarea D Y Z - sarea B Y Z| ≤ 2 * quadArea A B C D) := by
    have hgap : 0 ≤ sarea D Y Z - sarea B Y Z := by
      have e : sarea D Y Z - sarea B Y Z = sarea B D Y - sarea B D Z := by
        unfold sarea
        ring
      rw [e]
      linarith only [hYx, hZx]
    rw [abs_of_nonneg hgap]
    rcases mul_neg_iff.mp hYy with h' | h'
    · exact diagonal_spread hs hq hY hZ hYx h'.1 hZx h'.2 hclear
    · let flip := (⟨true, false, false⟩ : SquareSymmetry).apply
      have area_flip (X Y Z : Point) : sarea (flip X) (flip Y) (flip Z) = -sarea X Y Z := by
        change sarea (X.2, X.1) (Y.2, Y.1) (Z.2, Z.1) = _
        unfold sarea
        ring
      have hq' : ConvexQuad (flip A) (flip D) (flip C) (flip B) := by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hq
        unfold ConvexQuad
        simp only [area_flip]
        unfold sarea at h₁ h₂ h₃ h₄ ⊢
        exact ⟨by linarith only [h₃], by linarith only [h₂], by linarith only [h₁],
          by linarith only [h₄]⟩
      have hin {X : Point} (h : InQuad X A B C D) :
          InQuad (flip X) (flip A) (flip D) (flip C) (flip B) := by
        unfold InQuad
        simp only [area_flip]
        rw [sarea_swap₁₂ D A X, sarea_swap₁₂ C D X, sarea_swap₁₂ B C X,
          sarea_swap₁₂ A B X]
        simpa only [neg_neg] using And.intro h.2.2.2 ⟨h.2.2.1, h.2.1, h.1⟩
      have hxY : 0 < sarea (flip D) (flip B) (flip Y) := by
        rwa [area_flip, sarea_swap₁₂ B D Y, neg_neg]
      have hxZ : sarea (flip D) (flip B) (flip Z) < 0 := by
        rwa [area_flip, sarea_swap₁₂ B D Z, neg_neg]
      have hyY : 0 < sarea (flip A) (flip C) (flip Y) := by rw [area_flip]; linarith only [h'.1]
      have hyZ : sarea (flip A) (flip C) (flip Z) < 0 := by rw [area_flip]; linarith only [h'.2]
      let P₀ : Fin 6 → Point := ![A, B, C, D, Y, Z]
      have heq : ![flip A, flip D, flip C, flip B, flip Y, flip Z] =
          flip ∘ (P₀ ∘ Equiv.swap 1 3) := by
        funext i
        fin_cases i <;> rfl
      have hc' : s / 2 ≤ minTriangleArea ![flip A, flip D, flip C, flip B, flip Y, flip Z] := by
        rw [heq, SquareSymmetry.minTriangleArea_comp, minTriangleArea_comp_perm]
        exact hclear
      have hr := diagonal_spread hs hq' (hin hY) (hin hZ) hxY hyY hxZ hyZ hc'
      dsimp only at hr
      have harea : quadArea (flip A) (flip D) (flip C) (flip B) = quadArea A B C D := by
        simp only [quadArea, area_flip, sarea_swap₂₃ A C D, sarea_swap₂₃ A B C, neg_neg]
        ring
      rw [harea, area_flip, area_flip, neg_sub_neg] at hr
      exact hr
  rcases mul_neg_iff.mp hx with hx' | hx'
  · exact orient hO hP hx'.1 hx'.2 hy hmin
  · have hneg := orient hP hO hx'.2 hx'.1 (by rwa [mul_comm]) (by
      let P₀ : Fin 6 → Point := ![A, B, C, D, O, P]
      have heq : ![A, B, C, D, P, O] = P₀ ∘ Equiv.swap 4 5 := by
        funext i
        fin_cases i <;> rfl
      rw [heq, minTriangleArea_comp_perm]
      exact hmin)
    rwa [sarea_swap₂₃ D O P, sarea_swap₂₃ B O P, neg_sub_neg, abs_sub_comm] at hneg

end Heilbronn.Ten.QuadrilateralSpread
