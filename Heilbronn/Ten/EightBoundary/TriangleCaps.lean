module

public import Heilbronn.Ten.EightBoundary.BoundaryBounds

/-!
# The uniform AEF triangle cap

Sections 1–2 of `n10/hand/N8_TRIANGLE_CAPS.md`. Eliminate the side
spans from the boundary-ear inequalities. Two printed Bernstein expansions
then bound the doubled area of the actual triangle `AEF` by `69/100`.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary

private def capPolynomial (z : ℝ) : ℝ :=
  4 * (93 / 1000)^2 * z * (z - 93 / 1000) * (1 - z) -
    (31 / 100 - z) * (z * (1 - z) - 93 / 1000)^2

private theorem capPolynomial_pos {z : ℝ} (hz : 1 / 10 ≤ z) (hz' : z ≤ 31 / 100) :
    0 < capPolynomial z := by
  have combine {t n₀ n₁ n₂ n₃ n₄ n₅ d : ℝ}
      (ht : 0 ≤ t) (ht' : t ≤ 1) (hd : 0 < d)
      (h₀ : 0 < n₀) (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂) (h₃ : 0 ≤ n₃) (h₄ : 0 ≤ n₄)
      (h₅ : 0 < n₅) :
      0 < (n₀ * (1 - t)^5 + n₁ * 5 * t * (1 - t)^4 + n₂ * 10 * t^2 * (1 - t)^3 +
        n₃ * 10 * t^3 * (1 - t)^2 + n₄ * 5 * t^4 * (1 - t) + n₅ * t^5) / d := by
    have ht₀ : 0 ≤ 1 - t := by linarith
    apply div_pos _ hd
    have e₀ : 0 ≤ n₀ * (1 - t)^5 := by positivity
    have e₁ : 0 ≤ n₁ * 5 * t * (1 - t)^4 := by positivity
    have e₂ : 0 ≤ n₂ * 10 * t^2 * (1 - t)^3 := by positivity
    have e₃ : 0 ≤ n₃ * 10 * t^3 * (1 - t)^2 := by positivity
    have e₄ : 0 ≤ n₄ * 5 * t^4 * (1 - t) := by positivity
    have e₅ : 0 ≤ n₅ * t^5 := by positivity
    rcases ht.eq_or_lt with rfl | ht
    · simpa using h₀
    · have e₅' : 0 < n₅ * t^5 := by positivity
      linarith only [e₀, e₁, e₂, e₃, e₄, e₅']
  by_cases h : z ≤ 1 / 5
  · let t := 10 * z - 1
    have ht : 0 ≤ t := by dsimp [t]; linarith
    have ht' : t ≤ 1 := by dsimp [t]; linarith
    have hp := combine ht ht' (show (0 : ℝ) < 250000000000 by norm_num)
      (show (0 : ℝ) < 4976370 by norm_num) (show (0 : ℝ) ≤ 26598258 by norm_num)
      (show (0 : ℝ) ≤ 19963803 by norm_num) (show (0 : ℝ) ≤ 8758105 by norm_num)
      (show (0 : ℝ) ≤ 7616264 by norm_num) (show (0 : ℝ) < 24623380 by norm_num)
    convert hp using 1
    unfold capPolynomial t
    ring
  · let t := (100 * z - 20) / 11
    have ht : 0 ≤ t := by dsimp [t]; linarith
    have ht' : t ≤ 1 := by dsimp [t]; linarith
    have hp := combine ht ht' (show (0 : ℝ) < 25000000000000 by norm_num)
      (show (0 : ℝ) < 2462338000 by norm_num) (show (0 : ℝ) ≤ 4333120760 by norm_num)
      (show (0 : ℝ) ≤ 8399927317 by norm_num) (show (0 : ℝ) ≤ 15738884481 by norm_num)
      (show (0 : ℝ) ≤ 26467133562 by norm_num) (show (0 : ℝ) < 40145457870 by norm_num)
    convert hp using 1
    unfold capPolynomial t
    ring

private theorem triangle_cap_scalar {L J R T a e f : ℝ}
    (hL : 0 < L) (hJ : 0 < J) (hR : 0 < R) (hT : 0 < T) (hf : 0 < f) (hf' : f < 1)
    (ha : 93 / 1000 ≤ a * J) (he : 93 / 1000 ≤ (e - R) * J)
    (hL₁ : 93 / 1000 ≤ (f - T) * L)
    (hJ₁ : J ≤ 1 - (93 / 1000) / L - (93 / 1000) / R)
    (hL₂ : L ≤ 1 - a - (93 / 1000) / T) :
    1 - a - (e - a) * f < 69 / 100 := by
  let s : ℝ := 93 / 1000
  have hs : 0 < s := by norm_num [s]
  let α := s / J
  have hα : 0 < α := div_pos hs hJ
  have ha' : α ≤ a := (div_le_iff₀ hJ).2 ha
  have he' : α + R ≤ e := by
    have hh : α ≤ e - R := (div_le_iff₀ hJ).2 he
    linarith only [hh]
  have hf₁ : T + s / L ≤ f := by
    have hh : s / L ≤ f - T := (div_le_iff₀ hL).2 hL₁
    linarith only [hh]
  have harea : 1 - a - (e - a) * f ≤ 1 - α - R * (T + s / L) := by
    have hb := mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr hf'.le)
    have hc := mul_le_mul_of_nonneg_right he' hf.le
    have hd := mul_le_mul_of_nonneg_left hf₁ hR.le
    linarith only [hb, hc, hd]
  have hJ' : J = s / α := by dsimp [α]; field_simp
  rw [hJ'] at hJ₁
  let K := (α - s) * L - s * α
  let B := 1 - α - L
  have hKdef : (1 - s / L - s / α) * (α * L) = K := by dsimp [K]; field_simp; ring
  have hK : 0 < K := by
    have haux : s / R ≤ 1 - s / L - s / α := by linarith only [hJ₁]
    rw [← hKdef]
    exact mul_pos ((div_pos hs hR).trans_le haux) (mul_pos hα hL)
  have hB : 0 < B := by
    have haux : s / T ≤ B := by
      dsimp [B]
      linarith only [hL₂, ha']
    exact (div_pos hs hT).trans_le haux
  have hαs : s < α := by
    by_contra! h
    have hneg := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hL.le
    have hmul := mul_pos hs hα
    dsimp [K] at hK
    linarith only [hK, hneg, hmul]
  have hgap : 0 < α * (1 - α) - s := by
    have hprod := mul_pos (sub_pos.mpr hαs) hB
    dsimp [B, K] at hprod hK
    have hI : α * (1 - α) - s =
        (α - s) * (1 - α - L) + ((α - s) * L - s * α) := by ring
    rw [hI]
    exact add_pos hprod hK
  have hLα : 0 < 1 - α := by dsimp [B] at hB; linarith only [hL, hB]
  have hRK : s * α * L ≤ R * K := by
    have hj : s / R ≤ 1 - s / L - s / α := by linarith only [hJ₁]
    have hh := (div_le_iff₀ hR).1 hj
    have hh' := mul_le_mul_of_nonneg_right hh (mul_pos hα hL).le
    rw [show (1 - s / L - s / α) * R * (α * L) =
      R * ((1 - s / L - s / α) * (α * L)) by ring, hKdef] at hh'
    simpa only [mul_assoc] using hh'
  have hTB : s ≤ T * B := by
    have hh : s / T ≤ B := by dsimp [B]; linarith only [hL₂, ha']
    simpa only [mul_comm B T] using (div_le_iff₀ hT).1 hh
  have hprod : s^2 * α * (1 - α) ≤ R * (T + s / L) * (B * K) := by
    have h₂ : s * ((1 - α) / L) ≤ (T + s / L) * B := by
      have heq : s * ((1 - α) / L) = s + (s / L) * B := by
        dsimp [B]
        field_simp
        ring
      rw [heq, add_mul]
      exact add_le_add_left hTB _
    have h₂' : s * (1 - α) ≤ (T + s / L) * B * L := by
      have hh := mul_le_mul_of_nonneg_right h₂ hL.le
      have heq : s * ((1 - α) / L) * L = s * (1 - α) := by field_simp
      rwa [heq] at hh
    have hh := mul_le_mul hRK h₂' (mul_pos hs hLα).le (mul_pos hR hK).le
    apply le_of_mul_le_mul_right _ hL
    linarith only [hh]
  have hQ : 4 * (α - s) * (B * K) ≤ (α * (1 - α) - s)^2 := by
    have heq : (α * (1 - α) - s)^2 - 4 * (α - s) * (B * K) =
        ((α - s) * B - K)^2 := by dsimp [B, K]; ring
    nlinarith only [heq, sq_nonneg ((α - s) * B - K)]
  by_cases hαb : α ≥ 31 / 100
  · have hp : 0 < R * (T + s / L) := by positivity
    linarith only [harea, hαb, hp]
  · by_contra! hbad
    have hαa : 1 / 10 ≤ α := by
      by_contra! h
      have hh := mul_pos (sub_pos.mpr h) (show 0 < 9 / 10 - α by linarith)
      dsimp [s] at hgap
      nlinarith only [hgap, hh]
    have hpol := capPolynomial_pos hαa (le_of_not_ge hαb)
    change 0 < 4 * s^2 * α * (α - s) * (1 - α) -
      (31 / 100 - α) * (α * (1 - α) - s)^2 at hpol
    have hsum : R * (T + s / L) ≤ 31 / 100 - α := by linarith only [harea, hbad]
    have h₁ := mul_le_mul_of_nonneg_right hsum (mul_pos hB hK).le
    have h₂ := mul_le_mul_of_nonneg_right (hprod.trans h₁)
      (show 0 ≤ 4 * (α - s) by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 31 / 100 - α by linarith)
    linarith only [hpol, h₂, h₃]

/-- The six ears used in the `AEF` estimate also apply to projected contacts. -/
theorem sarea_AEF_lt_of_six_ears {a b c d e f g h : ℝ}
    (hord : EightAnchors a b c d e f g h)
    (t1 : boundaryThreshold ≤ b * (h - a)) (t2 : boundaryThreshold ≤ a * (c - b))
    (t3 : boundaryThreshold ≤ d * (c - b)) (t4 : boundaryThreshold ≤ (1 - c) * (e - d))
    (t7 : boundaryThreshold ≤ (1 - h) * (f - g)) (t8 : boundaryThreshold ≤ g * (h - a)) :
    sarea (0, a) (1, e) (f, 1) < 69 / 100 := by
  obtain ⟨_, hah, _, _, hbc, _, _, hde, _, hg, hgf, hf⟩ := hord
  rw [show sarea (0, a) (1, e) (f, 1) = 1 - a - (e - a) * f by unfold sarea; ring]
  apply triangle_cap_scalar (L := h - a) (J := c - b) (R := e - d) (T := f - g)
    (sub_pos.mpr hah) (sub_pos.mpr hbc) (sub_pos.mpr hde) (sub_pos.mpr hgf)
    (hg.trans hgf) hf t2
  · convert t3 using 1
    ring
  · convert t8 using 1
    ring
  · have h₁ := (div_le_iff₀ (sub_pos.mpr hah)).2 t1
    have h₂ := (div_le_iff₀ (sub_pos.mpr hde)).2 t4
    linarith only [h₁, h₂]
  · have h₁ := (div_le_iff₀ (sub_pos.mpr hgf)).2 t7
    linarith only [h₁]

private theorem sarea_AEF_lt_of_ears {a b c d e f g h : ℝ}
    (hord : EightAnchors a b c d e f g h) (budget : EarBudgets a b c d e f g h) :
    sarea (0, a) (1, e) (f, 1) < 69 / 100 :=
  sarea_AEF_lt_of_six_ears hord budget.t1 budget.t2 budget.t3 budget.t4 budget.t7 budget.t8

/-- The doubled area of the actual triangle `AEF` is less than `69/100`
in every competitive eight-contact configuration. -/
theorem sarea_AEF_lt {a b c d e f g h : ℝ} {O P : Point}
    (hord : EightAnchors a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P)) :
    sarea (0, a) (1, e) (f, 1) < 69 / 100 :=
  sarea_AEF_lt_of_ears hord (earBudgets_of_min hord hmin)

/-- The other seven square-symmetry images of the triangle `AEF` satisfy the
same cap. The transformed contact coordinates follow the cyclic order. -/
theorem sarea_symmetry_caps_of_ears {a b c d e f g h : ℝ}
    (hord : EightAnchors a b c d e f g h) (budget : EarBudgets a b c d e f g h) :
    sarea (c, 0) (1, d) (0, h) < 69 / 100 ∧
    sarea (1, d) (g, 1) (0, h) < 69 / 100 ∧
    sarea (0, a) (b, 0) (1, e) < 69 / 100 ∧
    sarea (b, 0) (1, e) (f, 1) < 69 / 100 ∧
    sarea (c, 0) (g, 1) (0, h) < 69 / 100 ∧
    sarea (c, 0) (1, d) (g, 1) < 69 / 100 ∧
    sarea (0, a) (b, 0) (f, 1) < 69 / 100 := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, hd, hde, he, hg, hgf, hf⟩ := hord
  have cap {a' b' c' d' e' f' g' h' : ℝ}
      (hA : EightAnchors a' b' c' d' e' f' g' h')
      (hB : EarBudgets a' b' c' d' e' f' g' h') :=
    sarea_AEF_lt_of_ears hA hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hA : EightAnchors (1 - h) g f (1 - e) (1 - d) c b (1 - a) := by
      unfold EightAnchors
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith only [ha, hah, hh, hb, hbc, hc, hd, hde, he, hg, hgf, hf]
    have hB : EarBudgets (1 - h) g f (1 - e) (1 - d) c b (1 - a) := by
      constructor <;> linarith only [budget.t1, budget.t2, budget.t3, budget.t4,
        budget.t5, budget.t6, budget.t7, budget.t8]
    have h' := cap hA hB
    unfold sarea at h' ⊢
    linarith only [h']
  · have hA : EightAnchors d (1 - c) (1 - b) a h (1 - g) (1 - f) e := by
      unfold EightAnchors
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith only [ha, hah, hh, hb, hbc, hc, hd, hde, he, hg, hgf, hf]
    have hB : EarBudgets d (1 - c) (1 - b) a h (1 - g) (1 - f) e := by
      constructor <;> linarith only [budget.t1, budget.t2, budget.t3, budget.t4,
        budget.t5, budget.t6, budget.t7, budget.t8]
    have h' := cap hA hB
    unfold sarea at h' ⊢
    linarith only [h']
  · have hA : EightAnchors (1 - e) (1 - f) (1 - g) (1 - h) (1 - a) (1 - b) (1 - c) (1 - d) := by
      unfold EightAnchors
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith only [ha, hah, hh, hb, hbc, hc, hd, hde, he, hg, hgf, hf]
    have hB : EarBudgets (1 - e) (1 - f) (1 - g) (1 - h) (1 - a) (1 - b) (1 - c) (1 - d) := by
      constructor <;> linarith only [budget.t1, budget.t2, budget.t3, budget.t4,
        budget.t5, budget.t6, budget.t7, budget.t8]
    have h' := cap hA hB
    unfold sarea at h' ⊢
    linarith only [h']
  · have hA : EightAnchors b a h g f e d c := by
      unfold EightAnchors
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith only [ha, hah, hh, hb, hbc, hc, hd, hde, he, hg, hgf, hf]
    have hB : EarBudgets b a h g f e d c := by
      constructor <;> linarith only [budget.t1, budget.t2, budget.t3, budget.t4,
        budget.t5, budget.t6, budget.t7, budget.t8]
    have h' := cap hA hB
    unfold sarea at h' ⊢
    linarith only [h']
  · have hA : EightAnchors (1 - c) d e (1 - f) (1 - g) h a (1 - b) := by
      unfold EightAnchors
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith only [ha, hah, hh, hb, hbc, hc, hd, hde, he, hg, hgf, hf]
    have hB : EarBudgets (1 - c) d e (1 - f) (1 - g) h a (1 - b) := by
      constructor <;> linarith only [budget.t1, budget.t2, budget.t3, budget.t4,
        budget.t5, budget.t6, budget.t7, budget.t8]
    have h' := cap hA hB
    unfold sarea at h' ⊢
    linarith only [h']
  · have hA : EightAnchors g (1 - h) (1 - a) b c (1 - d) (1 - e) f := by
      unfold EightAnchors
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith only [ha, hah, hh, hb, hbc, hc, hd, hde, he, hg, hgf, hf]
    have hB : EarBudgets g (1 - h) (1 - a) b c (1 - d) (1 - e) f := by
      constructor <;> linarith only [budget.t1, budget.t2, budget.t3, budget.t4,
        budget.t5, budget.t6, budget.t7, budget.t8]
    have h' := cap hA hB
    unfold sarea at h' ⊢
    linarith only [h']
  · have hA : EightAnchors (1 - f) (1 - e) (1 - d) (1 - c) (1 - b) (1 - a) (1 - h) (1 - g) := by
      unfold EightAnchors
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith only [ha, hah, hh, hb, hbc, hc, hd, hde, he, hg, hgf, hf]
    have hB : EarBudgets (1 - f) (1 - e) (1 - d) (1 - c) (1 - b) (1 - a) (1 - h) (1 - g) := by
      constructor <;> linarith only [budget.t1, budget.t2, budget.t3, budget.t4,
        budget.t5, budget.t6, budget.t7, budget.t8]
    have h' := cap hA hB
    unfold sarea at h' ⊢
    linarith only [h']

theorem sarea_symmetry_caps {a b c d e f g h : ℝ} {O P : Point}
    (hord : EightAnchors a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P)) :
    sarea (c, 0) (1, d) (0, h) < 69 / 100 ∧
    sarea (1, d) (g, 1) (0, h) < 69 / 100 ∧
    sarea (0, a) (b, 0) (1, e) < 69 / 100 ∧
    sarea (b, 0) (1, e) (f, 1) < 69 / 100 ∧
    sarea (c, 0) (g, 1) (0, h) < 69 / 100 ∧
    sarea (c, 0) (1, d) (g, 1) < 69 / 100 ∧
    sarea (0, a) (b, 0) (f, 1) < 69 / 100 :=
  sarea_symmetry_caps_of_ears hord (earBudgets_of_min hord hmin)

end Heilbronn.Ten.EightBoundary
