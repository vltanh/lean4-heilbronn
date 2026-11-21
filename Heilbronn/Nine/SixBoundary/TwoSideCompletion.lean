module

public import Heilbronn.Nine.SixBoundary.TwoSideProjection
public import Heilbronn.Nine.SevenBoundary.MixedAboveCompletion

/-! # Completion of the two-side-cap N family with a lower point

The six-boundary case with one free point in each side cap and the third below `HC`, in the
closed virtual triangle `(0,0)HC` (the lower-point companion of `SixBoundaryTwoSideUpper`, whose
assembly `SixBoundaryTwoSideUpper.twoSide_isOptimal_of_A₀_le` uses `twoSideLower_lt_A₀`).

Setting (`LowerSetting`): `nConfig a h b c d f X Y Q` with `NAnchors a h b c d f`, `X = (x, y)` in
the closed cap `CD(1,0)`, `Y = (z, w)` in the closed cap `FH(0,1)`, `Q = (r, t)` in the closed
virtual triangle `(0,0)HC`; no height-order or joining-line assumption. Competitive: least area
at least `A₀`, so every doubled area is at least `μ ≥ 2A₀ > s = 7/64`. With `L = h - a`,
`M = c - b`. The final step uses `SevenBoundaryMixedAboveCompletion.minTriangleArea_nConfig_lt_A₀` (exactly
seven contacts, strict bound).

Projecting `x` to `1` keeps every threshold when `(t - a)[AQX] ≤ 0`, and projecting `w` to `1`
keeps every threshold when `(r - b)[BQY] ≥ 0`. Scalar inequalities exclude the four quadrants of `Q`
relative to `(b, a)` in which both fail (`BadSigns`).

Results:
* `projection_obstruction`: the two sign conditions are sufficient for the two projections (`proj_X`,
  `proj_Y`: every triangle through the moved point keeps its doubled area at least the original
  minimum, `min_le_replace`), and their joint failure forces `sgn(y - a) = sgn(t - a) ≠ 0` and
  `sgn(z - b) = sgn(r - b) ≠ 0`;
* `quadrant_I_false`, `mixed_quadrants_false`, `quadrant_III_false`: the joint failure is
  impossible in each quadrant. The first uses geometric means and the bound
  `q³(1-q) ≤ 27/256`; the mixed cases use a monotone scalar relaxation, paired by
  transposition; the lower-left case uses Cauchy–Schwarz and `scalar_min_bound`,
  which bounds the resulting two-variable minimum by `16/147 < 7/64`;
* `twoSideLower_lt_A₀`: with exactly six contacts the least area is below `A₀` (one projection reaches seven
  contacts, where `SevenBoundaryMixedAboveCompletion.minTriangleArea_nConfig_lt_A₀` is strict).
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Nine.SixBoundaryTwoSideCompletion

open SixBoundary

/-- The standing setting in the competitive case: `X ∈ CD(1,0)`, `Y ∈ FH(0,1)`, `Q ∈ (0,0)HC`,
least area at least `A₀`. -/
def LowerSetting (a h b c d f : ℝ) (X Y Q : Point) : Prop :=
  NAnchors a h b c d f ∧ InCapR c d X ∧ InCapL f h Y ∧ Q ∈ unitSquare ∧ InT0 h c Q ∧
    A₀ ≤ minTriangleArea (nConfig a h b c d f X Y Q)

/-- Both sufficient projection conditions fail: `(t - a)[AQX] > 0` and `(r - b)[BQY] < 0`. -/
def BadSigns (a b : ℝ) (X Y Q : Point) : Prop :=
  0 < (Q.2 - a) * sarea (ptA a) Q X ∧ (Q.1 - b) * sarea (ptB b) Q Y < 0

/-! ### The points of the configuration by index (`rfl` rewrites at type `Point`) -/

/-! ### Replacing one point -/

/-- If a configuration differs from `P` only at the index `k`, and every triangle through `k`
has area at least `m ≤ minTriangleArea P`, then its least area is at least `m`. -/
theorem min_le_replace {P P' : Fin 9 → Point} {k : Fin 9} {m : ℝ}
    (hm : m ≤ minTriangleArea P) (hsame : ∀ i, i ≠ k → P' i = P i)
    (hk : ∀ i j, i ≠ k → j ≠ k → i ≠ j → m ≤ triangleArea (P' i) (P' j) (P' k)) :
    m ≤ minTriangleArea P' := by
  refine le_minTriangleArea (by norm_num) P' fun i j l hij hjl => ?_
  by_cases hi : i = k
  · subst hi
    rw [← triangleArea_cycle]
    exact hk j l (ne_of_gt hij) (ne_of_gt (hij.trans hjl)) (ne_of_lt hjl)
  by_cases hj : j = k
  · subst hj
    rw [triangleArea_cycle]
    exact hk l i (ne_of_gt hjl) hi (ne_of_gt (hij.trans hjl))
  by_cases hl : l = k
  · subst hl
    exact hk i j hi hj (ne_of_lt hij)
  rw [hsame i hi, hsame j hj, hsame l hl]
  exact hm.trans (minTriangleArea_le_of_lt P hij hjl)

theorem abs_sarea_swap₂₃ (p q r : Point) : |sarea p r q| = |sarea p q r| := by
  rw [sarea_swap₂₃, abs_neg]

theorem abs_sarea_swap₁₂ (p q r : Point) : |sarea q p r| = |sarea p q r| := by
  rw [sarea_swap₁₂, abs_neg]

/-- The indices other than `6`: an anchor, `Y` (`7`) or `Q` (`8`). -/
theorem idx6 (a h b c d f : ℝ) (X Y Q : Point) (i : Fin 9) (hi : i ≠ 6) :
    (∃ k : Fin 6, i.val = k.val ∧ nConfig a h b c d f X Y Q i = anchorPts a h b c d f k) ∨
      (i.val = 7 ∧ nConfig a h b c d f X Y Q i = Y) ∨
      (i.val = 8 ∧ nConfig a h b c d f X Y Q i = Q) := by
  obtain ⟨i, hi'⟩ := i
  interval_cases i
  · exact Or.inl ⟨0, rfl, rfl⟩
  · exact Or.inl ⟨1, rfl, rfl⟩
  · exact Or.inl ⟨2, rfl, rfl⟩
  · exact Or.inl ⟨3, rfl, rfl⟩
  · exact Or.inl ⟨4, rfl, rfl⟩
  · exact Or.inl ⟨5, rfl, rfl⟩
  · exact absurd rfl hi
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- The indices other than `7`: an anchor, `X` (`6`) or `Q` (`8`). -/
theorem idx7 (a h b c d f : ℝ) (X Y Q : Point) (i : Fin 9) (hi : i ≠ 7) :
    (∃ k : Fin 6, i.val = k.val ∧ nConfig a h b c d f X Y Q i = anchorPts a h b c d f k) ∨
      (i.val = 6 ∧ nConfig a h b c d f X Y Q i = X) ∨
      (i.val = 8 ∧ nConfig a h b c d f X Y Q i = Q) := by
  obtain ⟨i, hi'⟩ := i
  interval_cases i
  · exact Or.inl ⟨0, rfl, rfl⟩
  · exact Or.inl ⟨1, rfl, rfl⟩
  · exact Or.inl ⟨2, rfl, rfl⟩
  · exact Or.inl ⟨3, rfl, rfl⟩
  · exact Or.inl ⟨4, rfl, rfl⟩
  · exact Or.inl ⟨5, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact absurd rfl hi
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- Three kinds of points through the moved point `M`: anchors, and two further points `U`, `V`;
the pairwise doubled-area bounds give the bound for every pair of distinct indices. -/
theorem kinds_bound {a h b c d f μ : ℝ} {M U V : Point} {P : Fin 9 → Point} {k u v : ℕ}
    (hidx : ∀ i : Fin 9, i.val ≠ k →
      (∃ l : Fin 6, i.val = l.val ∧ P i = anchorPts a h b c d f l) ∨ (i.val = u ∧ P i = U) ∨
        (i.val = v ∧ P i = V))
    (_hu : 6 ≤ u) (_hv : 6 ≤ v) (_huv : u ≠ v)
    (bAA : ∀ l₁ l₂ : Fin 6, l₁ ≠ l₂ →
      μ ≤ |sarea (anchorPts a h b c d f l₁) (anchorPts a h b c d f l₂) M|)
    (bAU : ∀ l : Fin 6, μ ≤ |sarea (anchorPts a h b c d f l) U M|)
    (bAV : ∀ l : Fin 6, μ ≤ |sarea (anchorPts a h b c d f l) V M|)
    (bUV : μ ≤ |sarea U V M|) :
    ∀ i j : Fin 9, i.val ≠ k → j.val ≠ k → i ≠ j → μ ≤ |sarea (P i) (P j) M| := by
  intro i j hi hj hij
  have hval : i.val ≠ j.val := fun e => hij (Fin.ext e)
  rcases hidx i hi with ⟨l₁, e₁, p₁⟩ | ⟨e₁, p₁⟩ | ⟨e₁, p₁⟩ <;>
    rcases hidx j hj with ⟨l₂, e₂, p₂⟩ | ⟨e₂, p₂⟩ | ⟨e₂, p₂⟩ <;> rw [p₁, p₂]
  · exact bAA l₁ l₂ (fun e => hval (by rw [e₁, e₂, e]))
  · exact bAU l₁
  · exact bAV l₁
  · rw [abs_sarea_swap₁₂]; exact bAU l₂
  · exact absurd (e₁.trans e₂.symm) hval
  · exact bUV
  · rw [abs_sarea_swap₁₂]; exact bAV l₂
  · rw [abs_sarea_swap₁₂]; exact bUV
  · exact absurd (e₁.trans e₂.symm) hval

/-- The anchor-pair bound for unordered pairs. -/
theorem anchorPair_ne {a h b c d f μ : ℝ} {M : Point}
    (hB : SixBoundaryExterior.AnchorPairBound a h b c d f μ M) (l₁ l₂ : Fin 6) (hl : l₁ ≠ l₂) :
    μ ≤ |sarea (anchorPts a h b c d f l₁) (anchorPts a h b c d f l₂) M| := by
  rcases lt_or_gt_of_ne hl with h1 | h1
  · exact hB l₁ l₂ h1
  · rw [abs_sarea_swap₁₂]; exact hB l₂ l₁ h1

/-- **Projection of `X`**: under `(t - a)[AQX] ≤ 0` the least area does not decrease as `x`
moves to `x' ∈ [x, 1]`. -/
theorem proj_X {a h b c d f : ℝ} {X Y Q : Point} (hS : LowerSetting a h b c d f X Y Q)
    (h3 : (Q.2 - a) * sarea (ptA a) Q X ≤ 0) (x' : ℝ) (hxx : X.1 ≤ x') (hx1 : x' ≤ 1) :
    minTriangleArea (nConfig a h b c d f X Y Q) ≤
      minTriangleArea (nConfig a h b c d f (x', X.2) Y Q) := by
  obtain ⟨hN, hX, hY, hQ, hQT, hmin⟩ := hS
  set m := minTriangleArea (nConfig a h b c d f X Y Q) with hm
  have hμ : 7 / 64 ≤ 2 * m := by linarith [A₀_bounds.1]
  have hmin' : 2 * m / 2 ≤ minTriangleArea (nConfig a h b c d f X Y Q) := by linarith
  obtain ⟨XA, XQ, XA0⟩ :=
    (SixBoundaryTwoSideProjection.sideCap_projection hN hX hY hQ hQT hμ hmin').1 x' hxx hx1
  obtain ⟨XYa, XYq⟩ := SixBoundaryTwoSideProjection.pair_projection hN hX hY hQ hQT hμ hmin' x'
    Y.2 hxx hx1 le_rfl hY.1.2.2.2
  have bAU : ∀ l : Fin 6, 2 * m ≤ |sarea (anchorPts a h b c d f l) Y (x', X.2)| := fun l => by
    rw [abs_sarea_swap₂₃]; exact XYa l
  have bAV : ∀ l : Fin 6, 2 * m ≤ |sarea (anchorPts a h b c d f l) Q (x', X.2)| := by
    intro l
    rw [abs_sarea_swap₂₃]
    rcases eq_or_ne l 0 with rfl | hl
    · exact XA0 h3
    · exact XQ l hl
  have bUV : 2 * m ≤ |sarea Y Q (x', X.2)| := by
    have := XYq; rw [sarea_cycle] at this; exact this
  have K := kinds_bound (P := nConfig a h b c d f (x', X.2) Y Q) (k := 6) (u := 7) (v := 8)
    (fun i hi => idx6 a h b c d f (x', X.2) Y Q i (fun e => hi (by rw [e]; rfl)))
    (by norm_num) (by norm_num) (by norm_num) (anchorPair_ne XA) bAU bAV bUV
  refine min_le_replace (k := 6) le_rfl (fun i hi => ?_) (fun i j hi hj hij => ?_)
  · rcases idx6 a h b c d f (x', X.2) Y Q i hi with ⟨l, e, p⟩ | ⟨e, p⟩ | ⟨e, p⟩
    · rw [p]
      have := idx6 a h b c d f X Y Q i hi
      rcases this with ⟨l', e', p'⟩ | ⟨e', p'⟩ | ⟨e', p'⟩
      · rw [p', show l' = l from Fin.ext (by omega)]
      · have := l.isLt; omega
      · have := l.isLt; omega
    · rw [p]
      rcases idx6 a h b c d f X Y Q i hi with ⟨l', e', p'⟩ | ⟨e', p'⟩ | ⟨e', p'⟩
      · have := l'.isLt; omega
      · exact p'.symm
      · omega
    · rw [p]
      rcases idx6 a h b c d f X Y Q i hi with ⟨l', e', p'⟩ | ⟨e', p'⟩ | ⟨e', p'⟩
      · have := l'.isLt; omega
      · omega
      · exact p'.symm
  · have := K i j (fun e => hi (Fin.ext e)) (fun e => hj (Fin.ext e)) hij
    rw [triangleArea_eq, show nConfig a h b c d f (x', X.2) Y Q 6 = (x', X.2) from rfl]
    linarith

/-- **Projection of `Y`**: under `(r - b)[BQY] ≥ 0` the least area does not decrease as `w`
moves to `w' ∈ [w, 1]`. -/
theorem proj_Y {a h b c d f : ℝ} {X Y Q : Point} (hS : LowerSetting a h b c d f X Y Q)
    (h4 : 0 ≤ (Q.1 - b) * sarea (ptB b) Q Y) (w' : ℝ) (hww : Y.2 ≤ w') (hw1 : w' ≤ 1) :
    minTriangleArea (nConfig a h b c d f X Y Q) ≤
      minTriangleArea (nConfig a h b c d f X (Y.1, w') Q) := by
  obtain ⟨hN, hX, hY, hQ, hQT, hmin⟩ := hS
  set m := minTriangleArea (nConfig a h b c d f X Y Q) with hm
  have hμ : 7 / 64 ≤ 2 * m := by linarith [A₀_bounds.1]
  have hmin' : 2 * m / 2 ≤ minTriangleArea (nConfig a h b c d f X Y Q) := by linarith
  obtain ⟨YA, YQ, YB⟩ :=
    (SixBoundaryTwoSideProjection.sideCap_projection hN hX hY hQ hQT hμ hmin').2 w' hww hw1
  obtain ⟨XYa, XYq⟩ := SixBoundaryTwoSideProjection.pair_projection hN hX hY hQ hQT hμ hmin' X.1
    w' le_rfl hX.1.2.1 hww hw1
  have bAU : ∀ l : Fin 6, 2 * m ≤ |sarea (anchorPts a h b c d f l) X (Y.1, w')| := fun l =>
    XYa l
  have bAV : ∀ l : Fin 6, 2 * m ≤ |sarea (anchorPts a h b c d f l) Q (Y.1, w')| := by
    intro l
    rw [abs_sarea_swap₂₃]
    rcases eq_or_ne l 2 with rfl | hl
    · exact YB h4
    · exact YQ l hl
  have bUV : 2 * m ≤ |sarea X Q (Y.1, w')| := by
    have := XYq; rw [abs_sarea_swap₁₂] at this; exact this
  have K := kinds_bound (P := nConfig a h b c d f X (Y.1, w') Q) (k := 7) (u := 6) (v := 8)
    (fun i hi => idx7 a h b c d f X (Y.1, w') Q i (fun e => hi (by rw [e]; rfl)))
    (by norm_num) (by norm_num) (by norm_num) (anchorPair_ne YA) bAU bAV bUV
  refine min_le_replace (k := 7) le_rfl (fun i hi => ?_) (fun i j hi hj hij => ?_)
  · rcases idx7 a h b c d f X (Y.1, w') Q i hi with ⟨l, e, p⟩ | ⟨e, p⟩ | ⟨e, p⟩
    · rw [p]
      rcases idx7 a h b c d f X Y Q i hi with ⟨l', e', p'⟩ | ⟨e', p'⟩ | ⟨e', p'⟩
      · rw [p', show l' = l from Fin.ext (by omega)]
      · have := l.isLt; omega
      · have := l.isLt; omega
    · rw [p]
      rcases idx7 a h b c d f X Y Q i hi with ⟨l', e', p'⟩ | ⟨e', p'⟩ | ⟨e', p'⟩
      · have := l'.isLt; omega
      · exact p'.symm
      · omega
    · rw [p]
      rcases idx7 a h b c d f X Y Q i hi with ⟨l', e', p'⟩ | ⟨e', p'⟩ | ⟨e', p'⟩
      · have := l'.isLt; omega
      · omega
      · exact p'.symm
  · have := K i j (fun e => hi (Fin.ext e)) (fun e => hj (Fin.ext e)) hij
    rw [triangleArea_eq, show nConfig a h b c d f X (Y.1, w') Q 7 = (Y.1, w') from rfl]
    linarith

/-- In `LowerSetting`: if `(t - a)[AQX] ≤ 0`, moving `x` to any `x' ∈ [x, 1]` does not decrease
the least area; if `(r - b)[BQY] ≥ 0`, moving `w` to any `w' ∈ [w, 1]` does not decrease it; and
if both fail, then `(y - a)(t - a) > 0` and `(z - b)(r - b) > 0` (so `t ≠ a`, `r ≠ b`, and `Q`
lies in one of four open quadrants relative to `(b, a)`). -/
theorem projection_obstruction {a h b c d f : ℝ} {X Y Q : Point}
    (hS : LowerSetting a h b c d f X Y Q) :
    ((Q.2 - a) * sarea (ptA a) Q X ≤ 0 → ∀ x' : ℝ, X.1 ≤ x' → x' ≤ 1 →
      minTriangleArea (nConfig a h b c d f X Y Q) ≤
        minTriangleArea (nConfig a h b c d f (x', X.2) Y Q)) ∧
    (0 ≤ (Q.1 - b) * sarea (ptB b) Q Y → ∀ w' : ℝ, Y.2 ≤ w' → w' ≤ 1 →
      minTriangleArea (nConfig a h b c d f X Y Q) ≤
        minTriangleArea (nConfig a h b c d f X (Y.1, w') Q)) ∧
    (BadSigns a b X Y Q → 0 < (X.2 - a) * (Q.2 - a) ∧ 0 < (Y.1 - b) * (Q.1 - b)) := by
  refine ⟨proj_X hS, proj_Y hS, fun hbad => ?_⟩
  obtain ⟨hN, hX, hY, hQ, hQT, hmin⟩ := hS
  obtain ⟨g1, g2⟩ := hbad
  obtain ⟨⟨x0, -, -, -⟩, -⟩ := hX
  obtain ⟨q0, -, q1, -⟩ := hQ
  obtain ⟨⟨-, -, w0, -⟩, -⟩ := hY
  simp only [sarea] at g1 g2
  constructor
  · have : 0 < Q.1 * ((Q.2 - a) * (X.2 - a)) := by nlinarith [mul_nonneg x0 (sq_nonneg (Q.2 - a))]
    have := pos_of_mul_pos_right this q0
    linarith
  · have : 0 < Q.2 * ((Q.1 - b) * (Y.1 - b)) := by nlinarith [mul_nonneg w0 (sq_nonneg (Q.1 - b))]
    have := pos_of_mul_pos_right this q1
    linarith

/-! ### The four bad quadrants, by scalar inequalities -/

/-- The anchor, cap and area inequalities used by the quadrant proofs. -/
structure LowerFacts (a h b c d f x y z w r t : ℝ) : Prop where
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
  x1 : x ≤ 1
  hxc : c ≤ x
  y0 : 0 ≤ y
  hyd : y ≤ d
  w1 : w ≤ 1
  hwh : h ≤ w
  z0 : 0 ≤ z
  hzf : z ≤ f
  r0 : 0 ≤ r
  t0 : 0 ≤ t
  hrc : r ≤ c
  hth : t ≤ h
  cABC : 7 / 64 ≤ a * (c - b)
  cABH : 7 / 64 ≤ b * (h - a)
  cBCX : 7 / 64 ≤ (c - b) * y
  cAHY : 7 / 64 ≤ (h - a) * z
  cCDX : 7 / 64 ≤ d * (x - c) - (1 - c) * y
  cFHY : 7 / 64 ≤ (1 - h) * (f - z) - f * (1 - w)
  cHDF : 7 / 64 ≤ 1 - h + f * (h - d)
  cCDF : 7 / 64 ≤ 1 - c + d * (c - f)
  cAHQ : 7 / 64 ≤ (h - a) * r
  cBCQ : 7 / 64 ≤ (c - b) * t
  cHCQ : 7 / 64 ≤ c * (h - t) - h * r
  cABQ : 7 / 64 ≤ b * (t - a) + a * r

/-- The two first-quadrant bounds both force `7/64 ≤ q³(1-q) ≤ 27/256`. -/
private theorem first_quadrant_scalar {p q : ℝ} (hq : 0 < q)
    (hq1 : q < 1) (h₁ : 7 / 64 ≤ p * (q - p))
    (h₂ : 7 / 64 ≤ p * q * (1 - q)) : False := by
  have hq2 : 1 / 2 < q := by nlinarith [sq_nonneg (q - 2 * p)]
  have hmax : q ^ 3 * (1 - q) ≤ 27 / 256 := by
    have h := mul_nonneg (sq_nonneg (4 * q - 3))
      (show 0 ≤ 16 * q ^ 2 + 8 * q + 3 by positivity)
    nlinarith
  have hs : 7 / 64 ≤ q ^ 3 * (1 - q) := by
    by_cases h : p ≤ q ^ 2
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (mul_nonneg hq.le (by linarith : 0 ≤ 1 - q))]
    · have h : q ^ 2 ≤ p := le_of_not_ge h
      have hpos : 0 ≤ p + q ^ 2 - q := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 h) hpos]
  linarith

/-- First quadrant: geometric means turn the anchor and cap inequalities into the
two bounds of `first_quadrant_scalar`. -/
theorem quad_I {a h b c d f x y z w r t : ℝ}
    (H : LowerFacts a h b c d f x y z w r t) (ht : a ≤ t) (hr : b ≤ r)
    (hA : 7 / 64 ≤ r * (y - a) - (t - a) * x)
    (hB : 7 / 64 ≤ -((r - b) * w - t * (z - b))) : False := by
  have hc0 : 0 < c := H.hb.trans H.hbc
  have hh0 : 0 < h := H.ha.trans H.hah
  have hx0 : 0 ≤ x := hc0.le.trans H.hxc
  have hw0 : 0 ≤ w := hh0.le.trans H.hwh
  have hya : 0 ≤ y - a := by
    by_contra hn
    have hn : y - a < 0 := lt_of_not_ge hn
    nlinarith only [hA, mul_nonpos_of_nonneg_of_nonpos H.r0 hn.le,
      mul_nonneg (sub_nonneg.2 ht) hx0]
  have hzb : 0 ≤ z - b := by
    by_contra hn
    have hn : z - b < 0 := lt_of_not_ge hn
    nlinarith only [hB, mul_nonpos_of_nonneg_of_nonpos H.t0 hn.le,
      mul_nonneg (sub_nonneg.2 hr) hw0]
  have hya' : 7 / 64 ≤ c * (y - a) := by
    nlinarith only [hA, mul_nonneg (sub_nonneg.2 H.hrc) hya,
      mul_nonneg (sub_nonneg.2 ht) hx0]
  have hzb' : 7 / 64 ≤ h * (z - b) := by
    nlinarith only [hB, mul_nonneg (sub_nonneg.2 H.hth) hzb,
      mul_nonneg (sub_nonneg.2 hr) hw0]
  have hcapX : 7 / 64 ≤ (1 - c) * (h - y) := by
    nlinarith only [H.cCDX, mul_nonneg (sub_nonneg.2 H.x1)
      (H.ha.le.trans H.had), mul_nonneg (sub_nonneg.2 H.hdh) (sub_nonneg.2 H.hc.le)]
  have hcapY : 7 / 64 ≤ (1 - h) * (c - z) := by
    nlinarith only [H.cFHY, mul_nonneg (sub_nonneg.2 H.w1)
      (H.hb.le.trans H.hbf), mul_nonneg (sub_nonneg.2 H.hfc) (sub_nonneg.2 H.hh.le)]
  have hL : 7 / 64 ≤ (h - a) * c * (1 - c) := by
    nlinarith only [mul_le_mul_of_nonneg_left hcapX hc0.le,
      mul_le_mul_of_nonneg_left hya' (sub_nonneg.2 H.hc.le)]
  have hM : 7 / 64 ≤ (c - b) * h * (1 - h) := by
    nlinarith only [mul_le_mul_of_nonneg_left hcapY hh0.le,
      mul_le_mul_of_nonneg_left hzb' (sub_nonneg.2 H.hh.le)]
  let p := Real.sqrt ((h - a) * (c - b))
  let q := Real.sqrt (h * c)
  have hp : 0 < p := Real.sqrt_pos.2 (mul_pos (sub_pos.2 H.hah) (sub_pos.2 H.hbc))
  have hq : 0 < q := Real.sqrt_pos.2 (mul_pos hh0 hc0)
  have hp_sq : p ^ 2 = (h - a) * (c - b) :=
    Real.sq_sqrt (mul_nonneg (sub_pos.2 H.hah).le (sub_pos.2 H.hbc).le)
  have hq_sq : q ^ 2 = h * c := Real.sq_sqrt (mul_nonneg hh0.le hc0.le)
  have hq1 : q < 1 := by
    have hhc : h * c < 1 := by
      nlinarith only [H.hh, mul_nonneg hh0.le (sub_nonneg.2 H.hc.le)]
    nlinarith only [hhc, hq_sq, hq]
  have hhc : 2 * q ≤ h + c := by
    nlinarith only [hq_sq, hq, hh0, hc0, sq_nonneg (h - c)]
  have hcomp : (1 - h) * (1 - c) ≤ (1 - q) ^ 2 := by nlinarith only [hhc, hq_sq]
  have hanchor : (7 / 64 + p ^ 2) ^ 2 ≤ p ^ 2 * q ^ 2 := by
    have ha : 7 / 64 + p ^ 2 ≤ h * (c - b) := by nlinarith only [hp_sq, H.cABC]
    have hb : 7 / 64 + p ^ 2 ≤ c * (h - a) := by nlinarith only [hp_sq, H.cABH]
    have hm := mul_le_mul ha hb (by positivity) (mul_nonneg hh0.le (sub_pos.2 H.hbc).le)
    calc (7 / 64 + p ^ 2) ^ 2 ≤ (h * (c - b)) * (c * (h - a)) := by
          simpa only [pow_two] using hm
      _ = p ^ 2 * q ^ 2 := by rw [hp_sq, hq_sq]; ring
  have hs1 : 7 / 64 ≤ p * (q - p) := by
    have heq : p ^ 2 * q ^ 2 = (p * q) ^ 2 := by ring
    rw [heq] at hanchor
    have hs := (sq_le_sq₀ (by positivity) (mul_pos hp hq).le).1 hanchor
    nlinarith only [hs]
  have hprod : (7 / 64 : ℝ) ^ 2 ≤ p ^ 2 * q ^ 2 * (1 - q) ^ 2 := by
    have hm := mul_le_mul hL hM (by norm_num : (0 : ℝ) ≤ 7 / 64) (by linarith only [hL])
    have hc := mul_le_mul_of_nonneg_left hcomp (by positivity : 0 ≤ p ^ 2 * q ^ 2)
    have heq : ((h - a) * c * (1 - c)) * ((c - b) * h * (1 - h)) =
        p ^ 2 * q ^ 2 * ((1 - h) * (1 - c)) := by rw [hp_sq, hq_sq]; ring
    rw [heq] at hm
    nlinarith only [hm, hc]
  have hs2 : 7 / 64 ≤ p * q * (1 - q) := by
    have heq : p ^ 2 * q ^ 2 * (1 - q) ^ 2 = (p * q * (1 - q)) ^ 2 := by ring
    rw [heq] at hprod
    exact (sq_le_sq₀ (by norm_num) (by positivity)).1 hprod
  exact first_quadrant_scalar hq hq1 hs1 hs2

/-- Eliminate `L ≤ h-s/m`, then increase `h` to one. The difference of the
cleared numerators factors into nonnegative terms, giving `rm ≥ 2sc`. -/
private theorem mixed_relaxation {s h m r δ L c : ℝ}
    (hs : 0 < s) (hm : 0 < m) (hr : 0 < r) (hδ : 0 ≤ δ) (hL : 0 < L)
    (hh : h ≤ 1) (hc : c = m + r + δ)
    (hLM : L * m ≤ h * m - s) (hR : 0 ≤ h * (c - r) - s)
    (hbound : s * (h * (c - r) - s) ≤ (h * r * m - s * (c + (r + δ))) * L) :
    2 * s * c ≤ r * m := by
  have hD : 0 < h * m - s := (mul_pos hL hm).trans_le hLM
  have hD1 : 0 < m - s := lt_of_lt_of_le hD (by nlinarith only [mul_le_mul_of_nonneg_right hh hm.le])
  let K := h * r * m - s * (c + (r + δ))
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left
    ((mul_nonneg hs.le hR).trans hbound) hL
  let E := K * (h * m - s) - s * m * (h * (c - r) - s)
  have hE : 0 ≤ E := by
    have h₁ := mul_le_mul_of_nonneg_left hbound hm.le
    have h₂ := mul_le_mul_of_nonneg_left hLM hK
    dsimp [E, K] at *
    nlinarith only [h₁, h₂]
  let E₁ := (m - s) * (r * m - 2 * s * c) - s * m * δ
  have hid : E₁ * (h * m - s) - E * (m - s) =
      (1 - h) * m * (r * (h * m - s) * (m - s) + δ * s ^ 2) := by
    dsimp [E₁, E, K]
    rw [hc]
    ring
  have hdiff : 0 ≤ E₁ * (h * m - s) - E * (m - s) := by
    rw [hid]
    positivity
  have hE₁ : 0 ≤ E₁ := nonneg_of_mul_nonneg_left
    (by nlinarith only [hdiff, mul_nonneg hE hD1.le]) hD
  have hfinal : 0 ≤ (m - s) * (r * m - 2 * s * c) := by
    dsimp [E₁] at hE₁
    linarith [mul_nonneg (mul_nonneg hs.le hm.le) hδ]
  have := nonneg_of_mul_nonneg_right hfinal hD1
  linarith only [this]

/-- Mixed quadrant: the scalar relaxation forces `c ≥ 7/8`, leaving too little
room between the lower point and the cap to accommodate the required area. -/
theorem quad_M1 {a h b c d f x y z w r t : ℝ}
    (H : LowerFacts a h b c d f x y z w r t) (ht : a ≤ t) (hr : r ≤ b)
    (hA : 7 / 64 ≤ r * (y - a) - (t - a) * x)
    (hB : 7 / 64 ≤ (r - b) * w - t * (z - b)) : False := by
  let m := c - b
  let L := h - a
  have hm : 0 < m := sub_pos.2 H.hbc
  have hL : 0 < L := sub_pos.2 H.hah
  have hc0 : 0 < c := H.hb.trans H.hbc
  have hh0 : 0 < h := H.ha.trans H.hah
  have hr0 : 0 < r := by nlinarith only [H.cAHQ, hL]
  have hK : 0 ≤ b * L - 7 / 64 := sub_nonneg.2 H.cABH
  have htbound : c * t ≤ h * (c - r) - 7 / 64 := by nlinarith only [H.cHCQ]
  have hbad : 7 / 64 * L ≤ t * (b * L - 7 / 64) - (b - r) * h * L := by
    have h₁ := mul_le_mul_of_nonneg_right hB hL.le
    have h₂ := mul_le_mul_of_nonneg_left H.cAHY H.t0
    have h₃ := mul_le_mul_of_nonneg_left H.hwh (mul_nonneg (sub_nonneg.2 hr) hL.le)
    dsimp [L] at *
    nlinarith only [h₁, h₂, h₃]
  have hbound : 7 / 64 * (h * (c - r) - 7 / 64) ≤
      (h * r * m - 7 / 64 * (c + b)) * L := by
    have h₁ := mul_le_mul_of_nonneg_left hbad hc0.le
    have h₂ := mul_le_mul_of_nonneg_right htbound hK
    dsimp [L, m] at *
    nlinarith only [h₁, h₂]
  have hmul : 2 * (7 / 64) * c ≤ r * m := by
    apply mixed_relaxation (s := 7 / 64) (h := h) (δ := b - r) (L := L)
      (by norm_num) hm hr0 (sub_nonneg.2 hr) hL H.hh.le
    · dsimp [m]; ring
    · dsimp [m, L]; nlinarith only [H.cABC]
    · exact (mul_nonneg hc0.le H.t0).trans htbound
    · simpa only [add_sub_cancel] using hbound
  have hsum : 7 / 8 ≤ m + r := by
    have hsum0 : 0 < m + r := add_pos hm hr0
    have hsumc : m + r ≤ c := by dsimp [m]; linarith only [hr]
    have hpoly : 0 ≤ (m + r) * (m + r - 7 / 8) := by
      nlinarith only [hmul, hsumc, sq_nonneg (m - r)]
    have := nonneg_of_mul_nonneg_right hpoly hsum0
    linarith only [this]
  have hc : 7 / 8 ≤ c := by dsimp [m] at hsum; linarith only [hsum, hr]
  have ha : 7 / 64 ≤ a := by
    nlinarith only [H.cABC, mul_nonneg H.ha.le
      (show 0 ≤ 1 - (c - b) by linarith only [H.hb, H.hc])]
  have hya : 0 ≤ y - a := by
    by_contra hn
    have hn : y - a < 0 := lt_of_not_ge hn
    nlinarith only [hA, mul_nonpos_of_nonneg_of_nonpos H.r0 hn.le,
      mul_nonneg (sub_nonneg.2 ht) (hc0.le.trans H.hxc)]
  have hya' : 7 / 64 ≤ y - a := by
    nlinarith only [hA, mul_nonneg (sub_nonneg.2 ht) (hc0.le.trans H.hxc),
      mul_nonneg (show 0 ≤ 1 - r by linarith only [H.hrc, H.hc]) hya]
  have hcap : 7 / 64 ≤ (1 - c) * (1 - y) := by
    nlinarith only [H.cCDX, mul_nonneg (sub_nonneg.2 H.x1) (H.ha.le.trans H.had),
      mul_nonneg (sub_nonneg.2 H.hc.le) (show 0 ≤ 1 - d by linarith only [H.hdh, H.hh])]
  nlinarith only [hcap, ha, hya', mul_nonneg
    (show 0 ≤ 1 / 8 - (1 - c) by linarith only [hc])
    (show 0 ≤ 1 - y by linarith only [H.hyd, H.hdh, H.hh])]

/-- Transposition exchanges the two side caps and the two mixed quadrants. -/
theorem LowerFacts.transpose {a h b c d f x y z w r t : ℝ}
    (H : LowerFacts a h b c d f x y z w r t) : LowerFacts b c a h f d w z y x t r := by
  refine ⟨H.hb, H.hbc, H.hc, H.ha, H.hah, H.hh, H.hbf, H.hfc, H.had, H.hdh,
    H.w1, H.hwh, H.z0, H.hzf, H.x1, H.hxc, H.y0, H.hyd, H.t0, H.r0, H.hth, H.hrc,
    H.cABH, H.cABC, H.cAHY, H.cBCX, ?_, ?_, H.cCDF, H.cHDF, H.cBCQ, H.cAHQ, ?_, ?_⟩
  · nlinarith only [H.cFHY]
  · nlinarith only [H.cCDX]
  · nlinarith only [H.cHCQ]
  · nlinarith only [H.cABQ]

theorem quad_M2 {a h b c d f x y z w r t : ℝ}
    (H : LowerFacts a h b c d f x y z w r t) (ht : t ≤ a) (hr : b ≤ r)
    (hA : 7 / 64 ≤ -(r * (y - a) - (t - a) * x))
    (hB : 7 / 64 ≤ -((r - b) * w - t * (z - b))) : False := by
  exact quad_M1 H.transpose hr ht (by nlinarith only [hB]) (by nlinarith only [hA])

/-- On `0 < l,q < 1`, the minimum of `l²q²(1-l)` and
`q²(1-l)(1-q)/(1-lq)` is at most `16/147`. The second hypothesis is written
after multiplying by its positive denominator. The crossing point
`k = (1+l)/(1+l+l²)` reduces the middle ranges to one variable. -/
private theorem scalar_min_bound {l q s : ℝ} (hl : 0 < l) (hl1 : l < 1)
    (hq : 0 < q) (hq1 : q < 1)
    (hA : s ≤ l ^ 2 * q ^ 2 * (1 - l))
    (hB : s * (1 - l * q) ≤ q ^ 2 * (1 - l) * (1 - q)) : s ≤ 16 / 147 := by
  have hq0 : 0 ≤ q ^ 2 * (1 - q) := by positivity
  have hdq : 0 < 1 - l * q := by
    nlinarith only [hl1, mul_nonneg hl.le (sub_pos.2 hq1).le]
  by_cases hsmall : l ≤ 2 / 5
  · have hmax : l ^ 2 * (1 - l) ≤ 12 / 125 := by
      have hnonneg := mul_nonneg (sub_nonneg.2 hsmall)
        (show 0 ≤ 6 / 25 + 3 / 5 * l - l ^ 2 by
          nlinarith only [mul_nonneg hl.le (sub_nonneg.2 hsmall)])
      nlinarith only [hnonneg]
    have hq_sq : q ^ 2 ≤ 1 := by nlinarith only [hq, hq1]
    have hmul := mul_le_mul_of_nonneg_left hq_sq (by positivity : 0 ≤ l ^ 2 * (1 - l))
    nlinarith only [hA, hmax, hmul]
  by_cases hlarge : 2 / 3 ≤ l
  · have hratio : (1 - l) * (3 - 2 * q) ≤ 1 - l * q := by
      nlinarith only [mul_nonneg (sub_nonneg.2 hlarge) (sub_pos.2 hq1).le]
    have hcubic : q ^ 2 * (1 - q) < (3 - 2 * q) / 10 := by
      have h₁ := mul_nonneg hq.le (sq_nonneg (q - 3 / 4))
      have h₂ := sq_nonneg (q - 61 / 80)
      nlinarith only [h₁, h₂]
    have h₁ := mul_le_mul_of_nonneg_right hratio hq0
    have h₂ := mul_le_mul_of_nonneg_right hB (show 0 ≤ 3 - 2 * q by linarith only [hq1])
    have h₃ : s * (3 - 2 * q) ≤ q ^ 2 * (1 - q) := by
      have hp : (s * (3 - 2 * q)) * (1 - l * q) ≤
          (q ^ 2 * (1 - q)) * (1 - l * q) := by nlinarith only [h₁, h₂]
      exact le_of_mul_le_mul_right hp hdq
    have hs : s < 1 / 10 := by nlinarith only [h₃, hcubic, hq1]
    linarith only [hs]
  have hl2 : l ≤ 2 / 3 := le_of_not_ge hlarge
  let D := 1 + l + l ^ 2
  let k := (1 + l) / D
  have hD : 0 < D := by dsimp [D]; positivity
  have hkD : k * D = 1 + l := by dsimp [k]; field_simp
  have hk : 0 < k := by dsimp [k]; positivity
  have hk1 : k < 1 := by dsimp [k]; rw [div_lt_one hD]; dsimp [D]; nlinarith only [sq_pos_of_pos hl]
  have hk3 : 1 / 3 ≤ k := by
    dsimp [k]; rw [le_div_iff₀ hD]; dsimp [D]
    nlinarith only [mul_nonneg hl.le (sub_pos.2 hl1).le, hl]
  have hdk : 0 < 1 - l * k := by
    nlinarith only [hl1, mul_nonneg hl.le (sub_pos.2 hk1).le]
  have hN : 2 - (3 + l) * k + 2 * l * k ^ 2 < 0 := by
    have hpoly : l ^ 4 + l ^ 3 + 2 * l ^ 2 - l - 1 < 0 := by
      have hnonneg := mul_nonneg (sub_nonneg.2 hl2)
        (show 0 ≤ l ^ 3 + 5 / 3 * l ^ 2 + 28 / 9 * l + 29 / 27 by positivity)
      nlinarith only [hnonneg]
    have hid : (2 - (3 + l) * k + 2 * l * k ^ 2) * D ^ 2 =
        l ^ 4 + l ^ 3 + 2 * l ^ 2 - l - 1 := by
      dsimp [k, D]; field_simp; ring
    have hprod : (2 - (3 + l) * k + 2 * l * k ^ 2) * D ^ 2 < 0 := by rw [hid]; exact hpoly
    exact neg_of_mul_neg_left hprod (by positivity)
  let J := l ^ 2 * k ^ 2 * (1 - l)
  have hsJ : s ≤ J := by
    by_cases hqk : q ≤ k
    · have hqk2 : q ^ 2 ≤ k ^ 2 := (sq_le_sq₀ hq.le hk.le).2 hqk
      have := mul_le_mul_of_nonneg_left hqk2 (by positivity : 0 ≤ l ^ 2 * (1 - l))
      dsimp [J]; nlinarith only [hA, this]
    · have hqk : 0 ≤ q - k := by linarith only [hqk]
      have hcross : q ^ 2 * (1 - q) * (1 - l * k) ≤
          k ^ 2 * (1 - k) * (1 - l * q) := by
        have h₁ := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hqk hk.le) hN.le
        have h₂ := mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (sq_nonneg (q - k)) hdk.le) (show 1 - 3 * k ≤ 0 by linarith only [hk3])
        have h₃ : 0 ≤ (q - k) ^ 3 * (1 - l * k) := by positivity
        nlinarith only [h₁, h₂, h₃]
      have hJ : k ^ 2 * (1 - l) * (1 - k) = J * (1 - l * k) := by
        dsimp [J, k, D]; field_simp; ring
      have h₁ := mul_le_mul_of_nonneg_right hB hdk.le
      have h₂ := mul_le_mul_of_nonneg_left hcross (sub_pos.2 hl1).le
      have hp : s * ((1 - l * q) * (1 - l * k)) ≤
          J * ((1 - l * q) * (1 - l * k)) := by
        have hJ' := congrArg (· * (1 - l * q)) hJ
        nlinarith only [h₁, h₂, hJ']
      exact le_of_mul_le_mul_right hp (mul_pos hdq hdk)
  by_cases hmid : l ≤ 1 / 2
  · have hk9 : k ≤ 9 / 10 := by
      dsimp [k]; rw [div_le_iff₀ hD]; dsimp [D]
      nlinarith only [mul_nonneg (show 0 ≤ l - 2 / 5 by linarith only [hsmall])
        (show 0 ≤ 9 * l + 13 / 5 by positivity)]
    have hmax : l ^ 2 * (1 - l) ≤ 1 / 8 := by
      have hp : 0 ≤ 1 / 4 + l / 2 - l ^ 2 := by
        nlinarith only [mul_nonneg hl.le (sub_nonneg.2 hmid)]
      nlinarith only [mul_nonneg (sub_nonneg.2 hmid) hp]
    have hk_sq : k ^ 2 ≤ 81 / 100 := by nlinarith only [hk, hk9]
    have hm := mul_le_mul hmax hk_sq (sq_nonneg k) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    dsimp [J] at hsJ
    nlinarith only [hsJ, hm]
  · have hk6 : k ≤ 6 / 7 := by
      dsimp [k]; rw [div_le_iff₀ hD]; dsimp [D]
      nlinarith only [mul_nonneg (show 0 ≤ 2 * l - 1 by linarith only [hmid])
        (show 0 ≤ 3 * l + 1 by positivity)]
    have hmax : l ^ 2 * (1 - l) ≤ 4 / 27 := by
      nlinarith only [mul_nonneg (sq_nonneg (3 * l - 2))
        (show 0 ≤ 3 * l + 1 by positivity)]
    have hk_sq : k ^ 2 ≤ 36 / 49 := by nlinarith only [hk, hk6]
    have hm := mul_le_mul hmax hk_sq (sq_nonneg k) (by norm_num : (0 : ℝ) ≤ 4 / 27)
    dsimp [J] at hsJ
    nlinarith only [hsJ, hm]

/-- Replacing `h,c` by their geometric mean decreases the reciprocal sum. -/
private theorem reciprocal_geometric {h c q : ℝ} (hh : 0 < h) (hc : 0 < c)
    (hh1 : h < 1) (hc1 : c < 1) (hq : 0 < q) (hq1 : q < 1)
    (hq2 : q ^ 2 = h * c) : 2 / (1 - q) ≤ 1 / (1 - h) + 1 / (1 - c) := by
  have ham : 2 * q ≤ h + c := by nlinarith only [hq2, hq, hh, hc, sq_nonneg (h - c)]
  have heq : 1 / (1 - h) + 1 / (1 - c) = (2 - h - c) / ((1 - h) * (1 - c)) := by
    field_simp
    ring
  rw [heq, div_le_div_iff₀ (sub_pos.2 hq1) (mul_pos (sub_pos.2 hh1) (sub_pos.2 hc1))]
  nlinarith only [hq2, mul_nonneg (show 0 ≤ 1 + q by positivity)
    (show 0 ≤ h + c - 2 * q by linarith only [ham])]

/-- Cauchy–Schwarz in the ratio form used for the two remaining side gaps. -/
private theorem ratio_geometric {a b h c p q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hah : a < h) (hbc : b < c)
    (hp : 0 < p) (hq : 0 < q) (hpq : p < q)
    (hp2 : p ^ 2 = a * b) (hq2 : q ^ 2 = h * c) :
    2 * p / (q - p) ≤ a / (h - a) + b / (c - b) := by
  let S := a * c + b * h
  have hS0 : 0 ≤ S := by
    exact add_nonneg (mul_nonneg ha.le (hb.trans hbc).le) (mul_nonneg hb.le (ha.trans hah).le)
  have hprod : (p * q) ^ 2 = a * b * h * c := by rw [mul_pow, hp2, hq2]; ring
  have hS : 2 * (p * q) ≤ S := by
    apply (sq_le_sq₀ (by positivity) hS0).1
    dsimp [S]
    nlinarith only [hprod, sq_nonneg (a * c - b * h)]
  have hLM : (h - a) * (c - b) = q ^ 2 - S + p ^ 2 := by
    dsimp [S]; rw [hp2, hq2]; ring
  have heq : a / (h - a) + b / (c - b) =
      (S - 2 * p ^ 2) / ((h - a) * (c - b)) := by
    dsimp [S]; rw [hp2]; field_simp; ring
  rw [heq, div_le_div_iff₀ (sub_pos.2 hpq) (mul_pos (sub_pos.2 hah) (sub_pos.2 hbc))]
  rw [hLM]
  nlinarith only [mul_nonneg (show 0 ≤ p + q by positivity)
    (show 0 ≤ S - 2 * p * q by linarith only [hS])]

/-- Lower-left quadrant: geometric means and Cauchy–Schwarz give the two
incompatible bounds of `scalar_min_bound`, since `16/147 < 7/64`. -/
theorem quad_III {a h b c d f x y z w r t : ℝ}
    (H : LowerFacts a h b c d f x y z w r t) (ht : t ≤ a) (hr : r ≤ b)
    (hA : 7 / 64 ≤ -(r * (y - a) - (t - a) * x))
    (hB : 7 / 64 ≤ (r - b) * w - t * (z - b)) : False := by
  have hc0 : 0 < c := H.hb.trans H.hbc
  have hh0 : 0 < h := H.ha.trans H.hah
  have hL : 0 < h - a := sub_pos.2 H.hah
  have hM : 0 < c - b := sub_pos.2 H.hbc
  have hya : 0 ≤ a - y := by
    by_contra hn
    have hn : a - y < 0 := lt_of_not_ge hn
    nlinarith only [hA, mul_nonpos_of_nonneg_of_nonpos H.r0 hn.le,
      mul_nonneg (sub_nonneg.2 ht) (hc0.le.trans H.hxc)]
  have hzb : 0 ≤ b - z := by
    by_contra hn
    have hn : b - z < 0 := lt_of_not_ge hn
    nlinarith only [hB, mul_nonpos_of_nonneg_of_nonpos H.t0 hn.le,
      mul_nonneg (sub_nonneg.2 hr) (hh0.le.trans H.hwh)]
  have hbadA : 7 / 64 ≤ b * (a - y) := by
    nlinarith only [hA, mul_nonneg (sub_nonneg.2 hr) hya,
      mul_nonneg (sub_nonneg.2 ht) (hc0.le.trans H.hxc)]
  have hbadB : 7 / 64 ≤ a * (b - z) := by
    nlinarith only [hB, mul_nonneg (sub_nonneg.2 ht) hzb,
      mul_nonneg (sub_nonneg.2 hr) (hh0.le.trans H.hwh)]
  have habM : 7 / 64 * c ≤ a * b * (c - b) := by
    nlinarith only [mul_le_mul_of_nonneg_left hbadA hM.le,
      mul_le_mul_of_nonneg_left H.cBCX H.hb.le]
  have habL : 7 / 64 * h ≤ a * b * (h - a) := by
    nlinarith only [mul_le_mul_of_nonneg_left hbadB hL.le,
      mul_le_mul_of_nonneg_left H.cAHY H.ha.le]
  let p := Real.sqrt (a * b)
  let q := Real.sqrt (h * c)
  let g := Real.sqrt ((h - a) * (c - b))
  have hp : 0 < p := Real.sqrt_pos.2 (mul_pos H.ha H.hb)
  have hq : 0 < q := Real.sqrt_pos.2 (mul_pos hh0 hc0)
  have hg : 0 < g := Real.sqrt_pos.2 (mul_pos hL hM)
  have hp2 : p ^ 2 = a * b := Real.sq_sqrt (mul_nonneg H.ha.le H.hb.le)
  have hq2 : q ^ 2 = h * c := Real.sq_sqrt (mul_nonneg hh0.le hc0.le)
  have hg2 : g ^ 2 = (h - a) * (c - b) := Real.sq_sqrt (mul_nonneg hL.le hM.le)
  have hq1 : q < 1 := by
    have hhc : h * c < 1 := by
      nlinarith only [H.hh, mul_nonneg hh0.le (sub_nonneg.2 H.hc.le)]
    nlinarith only [hq2, hq, hhc]
  have hpg : p + g ≤ q := by
    let S := a * (c - b) + b * (h - a)
    have hS0 : 0 ≤ S := add_nonneg (mul_nonneg H.ha.le hM.le) (mul_nonneg H.hb.le hL.le)
    have hprod : (p * g) ^ 2 = (a * (c - b)) * (b * (h - a)) := by
      rw [mul_pow, hp2, hg2]; ring
    have hS : 2 * (p * g) ≤ S := by
      apply (sq_le_sq₀ (by positivity) hS0).1
      dsimp [S]
      nlinarith only [hprod, sq_nonneg (a * (c - b) - b * (h - a))]
    have hid : q ^ 2 = p ^ 2 + g ^ 2 + S := by
      dsimp [S]; rw [hp2, hq2, hg2]; ring
    apply (sq_le_sq₀ (by positivity) hq.le).1
    nlinarith only [hid, hS]
  have hpq : p < q := by linarith only [hpg, hg]
  have hsq : 7 / 64 * q ≤ p ^ 2 * (q - p) := by
    have hmul := mul_le_mul habM habL
      (by positivity : (0 : ℝ) ≤ 7 / 64 * h) (by linarith only [habM, hc0])
    have hprod : (7 / 64 * q) ^ 2 ≤ (p ^ 2 * g) ^ 2 := by
      have heq₁ : (7 / 64 * c) * (7 / 64 * h) = (7 / 64 * q) ^ 2 := by rw [mul_pow, hq2]; ring
      have heq₂ : (a * b * (c - b)) * (a * b * (h - a)) = (p ^ 2 * g) ^ 2 := by
        rw [mul_pow, hg2, hp2]; ring
      rwa [heq₁, heq₂] at hmul
    have hs := (sq_le_sq₀ (by positivity) (by positivity)).1 hprod
    have hgp : g ≤ q - p := by linarith only [hpg]
    exact hs.trans (mul_le_mul_of_nonneg_left hgp (sq_nonneg p))
  have hcapX : 7 / 64 ≤ (1 - c) * (h - y) := by
    nlinarith only [H.cCDX, mul_nonneg (sub_nonneg.2 H.x1) (H.ha.le.trans H.had),
      mul_nonneg (sub_nonneg.2 H.hdh) (sub_nonneg.2 H.hc.le)]
  have hcapY : 7 / 64 ≤ (1 - h) * (c - z) := by
    nlinarith only [H.cFHY, mul_nonneg (sub_nonneg.2 H.w1) (H.hb.le.trans H.hbf),
      mul_nonneg (sub_nonneg.2 H.hfc) (sub_nonneg.2 H.hh.le)]
  have hbudgetX : 7 / 64 * (1 - b) ≤ h * (c - b) * (1 - c) := by
    nlinarith only [mul_le_mul_of_nonneg_left hcapX hM.le,
      mul_le_mul_of_nonneg_left H.cBCX (sub_nonneg.2 H.hc.le)]
  have hbudgetY : 7 / 64 * (1 - a) ≤ c * (h - a) * (1 - h) := by
    nlinarith only [mul_le_mul_of_nonneg_left hcapY hL.le,
      mul_le_mul_of_nonneg_left H.cAHY (sub_nonneg.2 H.hh.le)]
  have hX : 7 / 64 * (1 / (1 - c) + b / (c - b)) ≤ q ^ 2 := by
    have heq : 7 / 64 * (1 / (1 - c) + b / (c - b)) =
        (7 / 64 * c * (1 - b)) / ((c - b) * (1 - c)) := by
      field_simp [hM.ne', (sub_pos.2 H.hc).ne']; ring
    rw [heq, div_le_iff₀ (mul_pos hM (sub_pos.2 H.hc))]
    rw [hq2]
    nlinarith only [mul_le_mul_of_nonneg_left hbudgetX hc0.le]
  have hY : 7 / 64 * (1 / (1 - h) + a / (h - a)) ≤ q ^ 2 := by
    have heq : 7 / 64 * (1 / (1 - h) + a / (h - a)) =
        (7 / 64 * h * (1 - a)) / ((h - a) * (1 - h)) := by
      field_simp [hL.ne', (sub_pos.2 H.hh).ne']; ring
    rw [heq, div_le_iff₀ (mul_pos hL (sub_pos.2 H.hh))]
    rw [hq2]
    nlinarith only [mul_le_mul_of_nonneg_left hbudgetY hh0.le]
  have hrec := reciprocal_geometric hh0 hc0 H.hh H.hc hq hq1 hq2
  have hrat := ratio_geometric H.ha H.hb H.hah H.hbc hp hq hpq hp2 hq2
  have hsum : 7 / 64 * (1 / (1 - q) + p / (q - p)) ≤ q ^ 2 := by
    simp only [div_eq_mul_inv] at hX hY hrec hrat ⊢
    nlinarith only [hX, hY, hrec, hrat]
  have hbound : 7 / 64 * (1 - p) ≤ q * (1 - q) * (q - p) := by
    have heq : 1 / (1 - q) + p / (q - p) =
        q * (1 - p) / ((1 - q) * (q - p)) := by field_simp; ring
    rw [heq] at hsum
    have hmul := mul_le_mul_of_nonneg_right hsum
      (mul_pos (sub_pos.2 hq1) (sub_pos.2 hpq)).le
    have hden : (1 - q) * (q - p) ≠ 0 := ne_of_gt (mul_pos (sub_pos.2 hq1) (sub_pos.2 hpq))
    rw [mul_assoc, div_mul_cancel₀ _ hden] at hmul
    apply le_of_mul_le_mul_right (a := q) _ hq
    nlinarith only [hmul]
  let l := p / q
  have hl : 0 < l := div_pos hp hq
  have hl1 : l < 1 := (div_lt_one hq).2 hpq
  have hlq : l * q = p := by dsimp [l]; field_simp
  have hA' : 7 / 64 ≤ l ^ 2 * q ^ 2 * (1 - l) := by
    apply le_of_mul_le_mul_right (a := q) _ hq
    have heq : (l ^ 2 * q ^ 2 * (1 - l)) * q = p ^ 2 * (q - p) := by rw [← hlq]; ring
    rw [heq]
    exact hsq
  have hB' : 7 / 64 * (1 - l * q) ≤ q ^ 2 * (1 - l) * (1 - q) := by
    have heq : q ^ 2 * (1 - l) * (1 - q) = q * (1 - q) * (q - p) := by rw [← hlq]; ring
    rw [hlq, heq]
    exact hbound
  have := scalar_min_bound hl hl1 hq hq1 hA' hB'
  norm_num at this


/-- The cap costs of `LowerSetting`. -/
theorem lower_areas1 {a h b c d f : ℝ} {X Y Q : Point} (hN : NAnchors a h b c d f)
    (hX : InCapR c d X) (hY : InCapL f h Y)
    (h7 : 7 / 128 ≤ minTriangleArea (nConfig a h b c d f X Y Q)) :
    7 / 64 ≤ (c - b) * X.2 ∧ 7 / 64 ≤ (h - a) * Y.1 ∧ 7 / 64 ≤ d * (X.1 - c) - (1 - c) * X.2 ∧
      7 / 64 ≤ (1 - h) * (f - Y.1) - f * (1 - Y.2) := by
  have hp : (0 : ℝ) < 7 / 128 := by norm_num
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc⟩ := hN
  obtain ⟨⟨x0, x1, y0, y1⟩, cX⟩ := hX
  obtain ⟨⟨z0, z1, w0, w1⟩, cY⟩ := hY
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := two_mul_le_sarea_of_nonneg hp (p := (b, 0)) (q := (c, 0)) (r := X)
      (by simp only [sarea]; nlinarith) (area_of_le_min h7 2 3 6)
    simp only [sarea] at this; linarith
  · have := sarea_le_of_nonpos hp (p := (0, a)) (q := (0, h)) (r := Y)
      (by simp only [sarea]; nlinarith) (area_of_le_min h7 0 1 7)
    simp only [sarea] at this; linarith
  · have := sarea_le_of_nonpos hp (p := (c, 0)) (q := (1, d)) (r := X) cX
      (area_of_le_min h7 3 4 6)
    simp only [sarea] at this; linarith
  · have := sarea_le_of_nonpos hp (p := (f, 1)) (q := (0, h)) (r := Y) cY
      (area_of_le_min h7 5 1 7)
    simp only [sarea] at this; linarith

/-- The costs of the lower point `Q`. -/
theorem lower_areas2 {a h b c d f : ℝ} {X Y Q : Point} (hN : NAnchors a h b c d f)
    (_hQ : Q ∈ unitSquare) (hQT : InT0 h c Q) (hABQ : 0 < sarea (ptA a) (ptB b) Q)
    (h7 : 7 / 128 ≤ minTriangleArea (nConfig a h b c d f X Y Q)) :
    7 / 64 ≤ (h - a) * Q.1 ∧ 7 / 64 ≤ (c - b) * Q.2 ∧ 7 / 64 ≤ c * (h - Q.2) - h * Q.1 ∧
      7 / 64 ≤ b * (Q.2 - a) + a * Q.1 := by
  have hp : (0 : ℝ) < 7 / 128 := by norm_num
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc⟩ := hN
  obtain ⟨q0, q1, q2⟩ := hQT
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := sarea_le_of_nonpos hp (p := (0, a)) (q := (0, h)) (r := Q)
      (by simp only [sarea]; nlinarith) (area_of_le_min h7 0 1 8)
    simp only [sarea] at this; linarith
  · have := two_mul_le_sarea_of_nonneg hp (p := (b, 0)) (q := (c, 0)) (r := Q)
      (by simp only [sarea]; nlinarith) (area_of_le_min h7 2 3 8)
    simp only [sarea] at this; linarith
  · have := sarea_le_of_nonpos hp (p := (0, h)) (q := (c, 0)) (r := Q)
      (by simp only [sarea] at q2 ⊢; linarith) (area_of_le_min h7 1 3 8)
    simp only [sarea] at this; linarith
  · have := two_mul_le_sarea_of_nonneg hp (p := (0, a)) (q := (b, 0)) (r := Q) hABQ.le
      (area_of_le_min h7 0 2 8)
    simp only [sarea] at this; linarith

/-- The facts of `LowerSetting`, from a competitive configuration. -/
theorem lowerFacts_of {a h b c d f : ℝ} {X Y Q : Point} (hS : LowerSetting a h b c d f X Y Q) :
    LowerFacts a h b c d f X.1 X.2 Y.1 Y.2 Q.1 Q.2 := by
  obtain ⟨hN, hX, hY, hQ, hQT, hmin⟩ := hS
  have h7 : 7 / 128 ≤ minTriangleArea (nConfig a h b c d f X Y Q) := A₀_bounds.1.le.trans hmin
  have hpos : 0 < minTriangleArea (nConfig a h b c d f X Y Q) := by linarith
  obtain ⟨⟨hxc, hy, hyd⟩, ⟨hzf, hz, hhw⟩, ⟨hr0, ht0, hT⟩⟩ :=
    SixBoundaryTwoSideProjection.orders hN hX hY hQ hQT hpos
  obtain ⟨hABC, hABH, hHDF, hCDF⟩ := SixBoundaryHull.anchor_areas hN h7
  have hABQ := (SixBoundaryExterior.not_inCap00 hN hX.1 hY.1 hQ hmin).2.2
  simp only [InCap00, not_and, not_le] at hABQ
  obtain ⟨hBCX, hAHY, hCDX, hFHY⟩ := lower_areas1 hN hX hY h7
  obtain ⟨hAHQ, hBCQ, hHCQ, hABQ2⟩ := lower_areas2 hN hQ hQT (hABQ hQ) h7
  have x1 := hX.1.2.1
  have w1 := hY.1.2.2.2
  clear hmin h7 hpos hABQ hX hY hQ hQT
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc⟩ := hN
  have hrc : Q.1 ≤ c := by
    have : h * Q.1 < h * c := by nlinarith [mul_nonneg (show (0:ℝ) ≤ c by linarith) ht0.le]
    exact (lt_of_mul_lt_mul_left this (by linarith)).le
  have hth : Q.2 ≤ h := by
    have : c * Q.2 < c * h := by nlinarith [mul_nonneg (show (0:ℝ) ≤ h by linarith) hr0.le]
    exact (lt_of_mul_lt_mul_left this (by linarith)).le
  exact ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc, x1, hxc.le, hy.le, hyd.le, w1, hhw.le,
    hz.le, hzf.le, hr0.le, ht0.le, hrc, hth, hABC, hABH, hBCX, hAHY, hCDX, hFHY,
    hHDF, hCDF, hAHQ, hBCQ, hHCQ, hABQ2⟩

/-- The two bad signs give area bounds for `AQX` and `BQY` in the quadrant of `Q`. -/
theorem bad_bounds {a h b c d f : ℝ} {X Y Q : Point} (hS : LowerSetting a h b c d f X Y Q)
    (hbad : BadSigns a b X Y Q) :
    (a < Q.2 → 7 / 64 ≤ Q.1 * (X.2 - a) - (Q.2 - a) * X.1) ∧
      (Q.2 < a → 7 / 64 ≤ -(Q.1 * (X.2 - a) - (Q.2 - a) * X.1)) ∧
      (b < Q.1 → 7 / 64 ≤ -((Q.1 - b) * Y.2 - Q.2 * (Y.1 - b))) ∧
      (Q.1 < b → 7 / 64 ≤ (Q.1 - b) * Y.2 - Q.2 * (Y.1 - b)) := by
  obtain ⟨hN, hX, hY, hQ, hQT, hmin⟩ := hS
  have h7 : 7 / 128 ≤ minTriangleArea (nConfig a h b c d f X Y Q) := A₀_bounds.1.le.trans hmin
  have bA := SixBoundaryTwoSideProjection.mu_le_abs (P := nConfig a h b c d f X Y Q) (μ := 7 / 64)
    (by linarith) 0 8 6
  have bB := SixBoundaryTwoSideProjection.mu_le_abs (P := nConfig a h b c d f X Y Q) (μ := 7 / 64)
    (by linarith) 2 8 7
  change 7 / 64 ≤ |sarea (0, a) Q X| at bA
  change 7 / 64 ≤ |sarea (b, 0) Q Y| at bB
  obtain ⟨g1, g2⟩ := hbad
  simp only [sarea] at g1 g2 bA bB
  have eA : (Q.1 - 0) * (X.2 - a) - (Q.2 - a) * (X.1 - 0) = Q.1 * (X.2 - a) - (Q.2 - a) * X.1 := by
    ring
  have eB : (Q.1 - b) * (Y.2 - 0) - (Q.2 - 0) * (Y.1 - b) = (Q.1 - b) * Y.2 - Q.2 * (Y.1 - b) := by
    ring
  rw [eA] at g1 bA
  rw [eB] at g2 bB
  refine ⟨fun ht => ?_, fun ht => ?_, fun hr => ?_, fun hr => ?_⟩
  · have : 0 < Q.1 * (X.2 - a) - (Q.2 - a) * X.1 := pos_of_mul_pos_right g1 (by linarith)
    rw [abs_of_pos this] at bA; exact bA
  · have : Q.1 * (X.2 - a) - (Q.2 - a) * X.1 < 0 := by
      by_contra hc; push Not at hc; nlinarith
    rw [abs_of_neg this] at bA; exact bA
  · have : (Q.1 - b) * Y.2 - Q.2 * (Y.1 - b) < 0 := by
      by_contra hc; push Not at hc; nlinarith
    rw [abs_of_neg this] at bB; exact bB
  · have : 0 < (Q.1 - b) * Y.2 - Q.2 * (Y.1 - b) := by
      by_contra hc; push Not at hc; nlinarith
    rw [abs_of_pos this] at bB; exact bB

/-- In `LowerSetting`, the joint failure of the two projection conditions is impossible with
`t > a`, `r > b`, by the geometric-mean bounds of `quad_I`. -/
theorem quadrant_I_false {a h b c d f : ℝ} {X Y Q : Point}
    (hS : LowerSetting a h b c d f X Y Q) (hbad : BadSigns a b X Y Q) (ht : a < Q.2)
    (hr : b < Q.1) : False := by
  have B := bad_bounds hS hbad
  exact quad_I (lowerFacts_of hS) ht.le hr.le (B.1 ht) (B.2.2.1 hr)

/-- In `LowerSetting`, the joint failure of the two projection conditions is impossible with
`t > a`, `r < b`, and with `t < a`, `r > b`, by the scalar relaxation of
`quad_M1` and its transpose `quad_M2`. -/
theorem mixed_quadrants_false {a h b c d f : ℝ} {X Y Q : Point}
    (hS : LowerSetting a h b c d f X Y Q) (hbad : BadSigns a b X Y Q)
    (hq : (a < Q.2 ∧ Q.1 < b) ∨ (Q.2 < a ∧ b < Q.1)) : False := by
  have B := bad_bounds hS hbad
  rcases hq with ⟨ht, hr⟩ | ⟨ht, hr⟩
  · exact quad_M1 (lowerFacts_of hS) ht.le hr.le (B.1 ht) (B.2.2.2 hr)
  · exact quad_M2 (lowerFacts_of hS) ht.le hr.le (B.2.1 ht) (B.2.2.1 hr)

/-- In `LowerSetting`, the joint failure of the two projection conditions is impossible with
`t < a`, `r < b`, by `quad_III` and the strict gap `16/147 < 7/64`. -/
theorem quadrant_III_false {a h b c d f : ℝ} {X Y Q : Point}
    (hS : LowerSetting a h b c d f X Y Q) (hbad : BadSigns a b X Y Q) (ht : Q.2 < a)
    (hr : Q.1 < b) : False := by
  have B := bad_bounds hS hbad
  exact quad_III (lowerFacts_of hS) ht.le hr.le (B.2.1 ht) (B.2.2.2 hr)

/-- A configuration with one free point `X` in the cap `CD(1,0)`, one `Y` in the cap `FH(0,1)`,
the third `Q` in the virtual triangle `(0,0)HC`, and exactly six boundary contacts, has least area
below `A₀`. (One of the two projection conditions holds; projecting that cap point to its side
keeps the least area and gives exactly seven contacts, where
`SevenBoundaryMixedAboveCompletion.minTriangleArea_nConfig_lt_A₀` is strict.) -/
theorem twoSideLower_lt_A₀ {a h b c d f : ℝ} {X Y Q : Point} (hN : NAnchors a h b c d f)
    (hX : InCapR c d X) (hY : InCapL f h Y) (hQ : Q ∈ unitSquare) (hQT : InT0 h c Q)
    (hsix : ExactlySixContacts X Y Q) :
    minTriangleArea (nConfig a h b c d f X Y Q) < A₀ := by
  by_contra hge
  push Not at hge
  have hS : LowerSetting a h b c d f X Y Q := ⟨hN, hX, hY, hQ, hQT, hge⟩
  obtain ⟨o3, o4, o5⟩ := projection_obstruction hS
  obtain ⟨⟨x0, x1, y0, y1⟩, ⟨z0, z1, w0, w1⟩, ⟨q0, q1, q2, q3⟩⟩ := hsix
  have opY : InOpenSquare Y := ⟨z0, z1, w0, w1⟩
  have opQ : InOpenSquare Q := ⟨q0, q1, q2, q3⟩
  have opX : InOpenSquare X := ⟨x0, x1, y0, y1⟩
  by_cases h3 : (Q.2 - a) * sarea (ptA a) Q X ≤ 0
  · have k := o3 h3 1 x1.le le_rfl
    have h7 : SevenBoundaryMixedAboveCompletion.ExactlySevenContacts ((1 : ℝ), X.2) Y Q :=
      Or.inl ⟨⟨⟨by norm_num, le_rfl, y0.le, y1.le⟩, Or.inr (Or.inl rfl), fun ⟨_, h⟩ => by
        rcases h with h | h <;> simp only at h <;> linarith⟩, opY, opQ⟩
    have := SevenBoundaryMixedAboveCompletion.minTriangleArea_nConfig_lt_A₀ hN h7
    linarith
  by_cases h4 : 0 ≤ (Q.1 - b) * sarea (ptB b) Q Y
  · have k := o4 h4 1 w1.le le_rfl
    have h7 : SevenBoundaryMixedAboveCompletion.ExactlySevenContacts X (Y.1, (1 : ℝ)) Q :=
      Or.inr (Or.inl ⟨opX, ⟨⟨z0.le, z1.le, by norm_num, le_rfl⟩, Or.inr (Or.inr (Or.inr rfl)),
        fun ⟨h, _⟩ => by rcases h with h | h <;> simp only at h <;> linarith⟩, opQ⟩)
    have := SevenBoundaryMixedAboveCompletion.minTriangleArea_nConfig_lt_A₀ hN h7
    linarith
  push Not at h3 h4
  have hbad : BadSigns a b X Y Q := ⟨h3, h4⟩
  obtain ⟨hya, hzb⟩ := o5 hbad
  have hta : Q.2 ≠ a := fun e => by rw [e] at hya; simp at hya
  have hrb : Q.1 ≠ b := fun e => by rw [e] at hzb; simp at hzb
  rcases lt_or_gt_of_ne hta with ht | ht <;> rcases lt_or_gt_of_ne hrb with hr | hr
  · exact quadrant_III_false hS hbad ht hr
  · exact mixed_quadrants_false hS hbad (Or.inr ⟨ht, hr⟩)
  · exact mixed_quadrants_false hS hbad (Or.inl ⟨ht, hr⟩)
  · exact quadrant_I_false hS hbad ht hr

end Heilbronn.Nine.SixBoundaryTwoSideCompletion
