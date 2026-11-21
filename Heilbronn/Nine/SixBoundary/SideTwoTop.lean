module

public import Heilbronn.Nine.SixBoundary.SideTwoTopScalar
public import Heilbronn.Nine.SixBoundary.SideTwoTopHull

/-! # One side-cap point and two opposite-cap points in N

The four-point endpoint lemma first makes the opposite-cap hull triangular:
its outer point `E` and inner point `O` satisfy `[DEF] ≥ 3s`, with
`s = 8/73`. The anchor and side-point areas give `b > 1/8`, `d > 1/2`.
The adjacent ear `[XDE] ≥ s` now contradicts the quadratic bound in
`SideTwoTopScalar.lean`. Only six area bounds are needed after the cap-hull
reduction. There is no radial-word enumeration or certificate table.

The coordinate helpers remain shared with the side-opposite case, as does
the hull geometry in `SideTwoTopHull.lean`. The public strict bounds,
including the transposed placement, preserve their statements.
-/

@[expose] public section
noncomputable section
namespace Heilbronn.Nine.SixBoundarySideTwoTop

open Heilbronn.Nine.SixBoundary SixRadial

/-- The full hull: the octagon `(V₀, …, V₇) = (A, B, C, X, D, E, F, H)`. -/
def octagon (a h b c d f : ℝ) (X E : Point) : Fin 8 → Point :=
  ![ptA a, ptB b, ptC c, X, ptD d, E, ptF f, ptH h]

/-- The nine points `A, B, C, X, D, E, F, H, O`, indexed as in the model. -/
def cfg (a h b c d f : ℝ) (X E O : Point) : ℕ → Point
  | 0 => (0, a)
  | 1 => (b, 0)
  | 2 => (c, 0)
  | 3 => X
  | 4 => (1, d)
  | 5 => E
  | 6 => (f, 1)
  | 7 => (0, h)
  | 8 => O
  | _ => (0, 0)

/-- The variables `a, h, b, c, d, f, x, y, e_x, e_y, o_x, o_y` (`0` beyond). -/
def zeta (a h b c d f : ℝ) (X E O : Point) : ℕ → ℝ
  | 0 => a
  | 1 => h
  | 2 => b
  | 3 => c
  | 4 => d
  | 5 => f
  | 6 => X.1
  | 7 => X.2
  | 8 => E.1
  | 9 => E.2
  | 10 => O.1
  | 11 => O.2
  | _ => 0

/-- The position in `nConfig` of the model point `i`. -/
def nIdx : Fin 9 → Fin 9 := ![0, 2, 3, 6, 4, 7, 5, 1, 8]

theorem nIdx_injective : Function.Injective nIdx := by decide

section Coordinates

variable {a h b c d f : ℝ} {X E O : Point}

theorem cfg_eq (i : Fin 9) : cfg a h b c d f X E O i = nConfig a h b c d f X E O (nIdx i) := by
  fin_cases i <;> rfl

theorem cfg_oct (i : ℕ) (hi : i < 8) :
    cfg a h b c d f X E O i = octagon a h b c d f X E ⟨i, hi⟩ := by
  interval_cases i <;> rfl

theorem octV_eq (i : Fin 8) : octV a h b c d f X.1 X.2 E.1 E.2 i = cfg a h b c d f X E O i := by
  fin_cases i <;> rfl

theorem cfg_area (hmin : 4 / 73 ≤ minTriangleArea (nConfig a h b c d f X E O)) {i j k : ℕ}
    (hi : i < 9) (hj : j < 9) (hk : k < 9) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    8 / 73 ≤ |sarea (cfg a h b c d f X E O i) (cfg a h b c d f X E O j)
      (cfg a h b c d f X E O k)| := by
  have e := fun (n : ℕ) (hn : n < 9) => cfg_eq (a := a) (h := h) (b := b) (c := c) (d := d)
    (f := f) (X := X) (E := E) (O := O) ⟨n, hn⟩
  simp only at e
  rw [e i hi, e j hj, e k hk]
  have hne : ∀ {m n : ℕ} (hm : m < 9) (hn : n < 9), m ≠ n → nIdx ⟨m, hm⟩ ≠ nIdx ⟨n, hn⟩ :=
    fun hm hn hmn h => hmn (by have := nIdx_injective h; simpa using this)
  exact nConfig_area hmin _ _ _ (hne hi hj hij) (hne hj hk hjk) (hne hi hk hik)

/-- An area with a known nonnegative expression. -/
theorem area_ge (hmin : 4 / 73 ≤ minTriangleArea (nConfig a h b c d f X E O)) {i j k : ℕ}
    (hi : i < 9) (hj : j < 9) (hk : k < 9) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {V : ℝ}
    (e : sarea (cfg a h b c d f X E O i) (cfg a h b c d f X E O j) (cfg a h b c d f X E O k) = V)
    (hV : 0 ≤ V) : 8 / 73 ≤ V := by
  have := cfg_area hmin hi hj hk hij hjk hik
  rwa [e, abs_of_nonneg hV] at this

/-- The four N-configuration areas of the anchors and the side point, from the least area. -/
theorem side_areas {Y Z : Point} (hN : NAnchors a h b c d f) (hX : InCapR c d X)
    (hmin : 4 / 73 ≤ minTriangleArea (nConfig a h b c d f X Y Z)) :
    8 / 73 ≤ a * (c - b) ∧ 8 / 73 ≤ b * (h - a) ∧ 8 / 73 ≤ (c - b) * X.2 ∧
      8 / 73 ≤ d * (X.1 - c) - (1 - c) * X.2 := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc⟩ := hN
  obtain ⟨⟨x0, x1, y0, y1⟩, hXc⟩ := hX
  have g : ∀ {p q r : Point} {V : ℝ}, 8 / 73 ≤ |sarea p q r| → sarea p q r = V → 0 ≤ V →
      8 / 73 ≤ V := fun h1 e h0 => by rwa [e, abs_of_nonneg h0] at h1
  refine ⟨g (nConfig_area hmin 0 2 3) (by simp [nConfig, sarea]; ring) (by nlinarith),
    g (nConfig_area hmin 0 2 1) (by simp [nConfig, sarea]) (by nlinarith),
    g (nConfig_area hmin 2 3 6) (by simp [nConfig, sarea]) (by nlinarith),
    g (nConfig_area hmin 3 6 4) (by simp [nConfig, sarea]; ring)
      (by simp only [sarea] at hXc; linarith)⟩

end Coordinates

section Claims

variable {a h b c d f : ℝ} {X Y Z : Point}

set_option linter.unusedVariables false in
/-- `δ = (1-d)(1-f) < 7/16 < 4s` (`f ≥ b > 1/8`, `d > 1/2`). -/
theorem delta_lt (hN : NAnchors a h b c d f)
    (hX : InCapR c d X) (hY : InCapT d f Y) (hZ : InCapT d f Z)
    (hmin : 4 / 73 ≤ minTriangleArea (nConfig a h b c d f X Y Z)) :
    (1 - d) * (1 - f) < 7 / 16 ∧ (7 / 16 : ℝ) < 4 * (8 / 73) := by
  obtain ⟨hABC, hABH, hBCX, hCXD⟩ := side_areas hN hX hmin
  have hN' := hN
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc⟩ := hN'
  obtain ⟨⟨x0, x1, y0, y1⟩, -⟩ := hX
  obtain ⟨-, hb8, -, -, hd2, -⟩ := side_bounds hN x1 y0 hABC hABH hBCX hCXD
  refine ⟨?_, by norm_num⟩
  have h1 : 0 < 1 - d := by linarith
  have := mul_lt_mul_of_pos_left (show 1 - f < 7 / 8 by linarith) h1
  have := mul_lt_mul_of_pos_right (show 1 - d < 1 / 2 by linarith) (show (0 : ℝ) < 7 / 8 by norm_num)
  linarith

/-- The hull of `D, F` and the two cap points is a triangle (a quadrilateral hull would force
`δ ≥ 4s` by the four-point endpoint lemma `TypeII.fourPointEndpointLemma`, contrary to
`delta_lt`): naming its outer vertex `E` and inner point `O`, `O ∈ int(DEF)`, `[DEF] ≥ 3s`
and `δ ≥ 3s`. -/
theorem exists_triangular_cap (hN : NAnchors a h b c d f)
    (hX : InCapR c d X) (hY : InCapT d f Y) (hZ : InCapT d f Z)
    (hmin : 4 / 73 ≤ minTriangleArea (nConfig a h b c d f X Y Z)) :
    ∃ E O : Point, ((E = Y ∧ O = Z) ∨ (E = Z ∧ O = Y)) ∧ InTriangle O (ptD d) E (ptF f) ∧
      3 * (8 / 73) ≤ sarea (ptD d) E (ptF f) ∧ 3 * (8 / 73) ≤ (1 - d) * (1 - f) := by
  have hdel := (delta_lt hN hX hY hZ hmin).1
  have hN' := hN
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc⟩ := hN'
  have hd1 : d < 1 := by linarith
  have hf1 : f < 1 := by linarith
  have hpos : 0 < minTriangleArea (nConfig a h b c d f X Y Z) := by linarith
  -- the signs
  have nY := nConfig_area hmin 4 5 7
  have nZ := nConfig_area hmin 4 5 8
  have nYZD := nConfig_area hmin 4 7 8
  have nYZF := nConfig_area hmin 5 7 8
  change 8 / 73 ≤ |sarea (ptD d) (ptF f) Y| at nY
  change 8 / 73 ≤ |sarea (ptD d) (ptF f) Z| at nZ
  change 8 / 73 ≤ |sarea (ptD d) Y Z| at nYZD
  change 8 / 73 ≤ |sarea (ptF f) Y Z| at nYZF
  have sY : sarea (ptD d) (ptF f) Y < 0 := by
    rcases hY.2.lt_or_eq with h | h
    · exact h
    · rw [h, abs_zero] at nY; norm_num at nY
  have sZ : sarea (ptD d) (ptF f) Z < 0 := by
    rcases hZ.2.lt_or_eq with h | h
    · exact h
    · rw [h, abs_zero] at nZ; norm_num at nZ
  have nz : ∀ {x : ℝ}, 8 / 73 ≤ |x| → x ≠ 0 := fun h e => by rw [e, abs_zero] at h; norm_num at h
  -- the four-point endpoint lemma in the virtual triangle `DF(1,1)`
  have hT := TypeII.fourPointEndpointLemma (ptD d) (ptF f) (1, 1) Y Z (capT_mem hd1 hf1 hY)
    (capT_mem hd1 hf1 hZ)
  have hsub : 4 / 73 ≤ minTriangleArea ![ptD d, ptF f, Y, Z] := by
    have e : ![ptD d, ptF f, Y, Z] = nConfig a h b c d f X Y Z ∘ ![4, 5, 7, 8] := by
      funext m; fin_cases m <;> rfl
    rw [e]
    exact hmin.trans (le_min_comp (by norm_num) _ (by decide))
  have harea : triangleArea (ptD d) (ptF f) (1, 1) = (1 - d) * (1 - f) / 2 := by
    rw [triangleArea_eq, show sarea (ptD d) (ptF f) (1, 1) = -((1 - d) * (1 - f)) by
      simp only [sarea]; ring, abs_neg, abs_of_pos (by nlinarith)]
  have quad : ¬ TypeII.TriangularHull ![ptD d, ptF f, Y, Z] → False := fun hq => by
    have := hT.2 hq
    rw [harea] at this
    linarith
  -- the area bounds for a triangle `DEF` containing `O`
  have tri : ∀ E O : Point, InTriangle O (ptD d) E (ptF f) → 8 / 73 ≤ |sarea (ptD d) E O| →
      8 / 73 ≤ |sarea E (ptF f) O| → 8 / 73 ≤ |sarea (ptF f) (ptD d) O| → E ∈ unitSquare →
      3 * (8 / 73) ≤ sarea (ptD d) E (ptF f) ∧ 3 * (8 / 73) ≤ (1 - d) * (1 - f) := by
    intro E O hin a1 a2 a3 hE
    obtain ⟨i1, i2, i3⟩ := hin
    rw [abs_of_pos i1] at a1; rw [abs_of_pos i2] at a2; rw [abs_of_pos i3] at a3
    have e := sarea_add_sarea_add_sarea (ptD d) E (ptF f) O
    obtain ⟨e0, e1, e2, e3⟩ := hE
    have hDEF : 3 * (8 / 73) ≤ sarea (ptD d) E (ptF f) := by linarith
    refine ⟨hDEF, ?_⟩
    have : (1 - d) * (1 - f) - sarea (ptD d) E (ptF f) = (1 - d) * (1 - E.1) + (1 - f) * (1 - E.2) := by
      simp only [sarea]; ring
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - d) (by linarith : (0 : ℝ) ≤ 1 - E.1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - f) (by linarith : (0 : ℝ) ≤ 1 - E.2)]
  rcases lt_or_gt_of_ne (nz nYZD) with s1 | s1 <;> rcases lt_or_gt_of_ne (nz nYZF) with s2 | s2
  · -- quadrilateral `D Z Y F`
    exfalso
    refine quad fun ht => quad_not_triangular (P0 := ptD d) (P1 := Z) (P2 := Y) (P3 := ptF f)
      (by simp only [sarea] at s1 s2 sY sZ ⊢; linarith) (by simp only [sarea] at s1 s2 sY sZ ⊢; linarith)
      (by simp only [sarea] at s1 s2 sY sZ ⊢; linarith)
      (by simp only [sarea] at s1 s2 sY sZ ⊢; linarith) ?_
    have e : ![ptD d, Z, Y, ptF f] ∘ (Equiv.swap (1 : Fin 4) 3) = ![ptD d, ptF f, Y, Z] := by
      funext m; fin_cases m <;> rfl
    exact TypeII.triangularHull_comp_perm _ (Equiv.swap (1 : Fin 4) 3) (by rw [e]; exact ht)
  · -- `Y` inside `D Z F`
    have hin : InTriangle Y (ptD d) Z (ptF f) :=
      ⟨by simp only [sarea] at s1 s2 sY sZ ⊢; linarith, by simp only [sarea] at s1 s2 sY sZ ⊢; linarith,
        by simp only [sarea] at s1 s2 sY sZ ⊢; linarith⟩
    obtain ⟨t1, t2⟩ := tri Z Y hin (nConfig_area hmin 4 8 7) (nConfig_area hmin 8 5 7)
      (nConfig_area hmin 5 4 7) hZ.1
    exact ⟨Z, Y, Or.inr ⟨rfl, rfl⟩, hin, t1, t2⟩
  · -- `Z` inside `D Y F`
    have hin : InTriangle Z (ptD d) Y (ptF f) :=
      ⟨s1, by simp only [sarea] at s1 s2 sY sZ ⊢; linarith, by simp only [sarea] at s1 s2 sY sZ ⊢; linarith⟩
    obtain ⟨t1, t2⟩ := tri Y Z hin (nConfig_area hmin 4 7 8) (nConfig_area hmin 7 5 8)
      (nConfig_area hmin 5 4 8) hY.1
    exact ⟨Y, Z, Or.inl ⟨rfl, rfl⟩, hin, t1, t2⟩
  · -- quadrilateral `D Y Z F`
    exfalso
    refine quad fun ht => quad_not_triangular (P0 := ptD d) (P1 := Y) (P2 := Z) (P3 := ptF f)
      s1 (by simp only [sarea] at s1 s2 sY sZ ⊢; linarith)
      (by simp only [sarea] at s1 s2 sY sZ ⊢; linarith) (by simp only [sarea] at s1 s2 sY sZ ⊢; linarith) ?_
    have e : ![ptD d, Y, Z, ptF f] ∘ (Equiv.swap (1 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) =
        ![ptD d, ptF f, Y, Z] := by
      funext m; fin_cases m <;> rfl
    exact TypeII.triangularHull_comp_perm _ _ (by rw [e]; exact ht)

/-- Every configuration with N anchors, one free point in the side cap `CD(1,0)` and two free
points in the opposite cap `DF(1,1)` (square-side contacts and both possible hulls of the four
opposite-cap points included) has minimum ordinary triangle area strictly below `4/73 < A₀`. -/
theorem sideTwoTop_lt (hN : NAnchors a h b c d f)
    (hX : InCapR c d X) (hY : InCapT d f Y) (hZ : InCapT d f Z) :
    minTriangleArea (nConfig a h b c d f X Y Z) < 4 / 73 ∧ (4 / 73 : ℝ) < A₀ := by
  refine ⟨?_, by linarith [A₀_bounds.2.1]⟩
  by_contra hge
  push Not at hge
  obtain ⟨E, O, hEO, -, hDEF, -⟩ := exists_triangular_cap hN hX hY hZ hge
  have hmin : 4 / 73 ≤ minTriangleArea (nConfig a h b c d f X E O) := by
    rcases hEO with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hge
    · rw [show nConfig a h b c d f X E O = nConfig a h b c d f X O E ∘ Equiv.swap 7 8 by
        funext i; fin_cases i <;> rfl, minTriangleArea_comp_perm]
      exact hge
  have hE : InCapT d f E := by
    rcases hEO with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hY
    · exact hZ
  obtain ⟨hABC, hABH, hBCX, hCXD⟩ := side_areas hN hX hmin
  obtain ⟨-, hb8, -, -, hdhalf, -, -, -, -, hdy, -⟩ :=
    side_bounds hN hX.1.2.1 hX.1.2.2.1 hABC hABH hBCX hCXD
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc⟩ := hN
  obtain ⟨ex0, ex1, ey0, ey1⟩ := hE.1
  have hd1 : d < 1 := hdh.trans_lt hh
  have hf1 : f < 1 := hfc.trans_lt hc
  have hyd : X.2 ≤ d := by linarith only [hdy]
  have hDEF' : 24 / 73 ≤ (1 - d) * (E.1 - f) - (1 - f) * (1 - E.2) := by
    simp only [sarea] at hDEF
    nlinarith only [hDEF]
  have hEy : d ≤ E.2 := by
    by_contra hn
    have h₁ := mul_pos (sub_pos.2 hf1) (show 0 < d - E.2 by linarith only [hn])
    have h₂ := mul_nonneg (sub_pos.2 hd1).le (sub_nonneg.2 ex1)
    nlinarith only [hDEF', h₁, h₂]
  have harea : 0 ≤ sarea X (1, d) E := by
    have h₁ := mul_nonneg (sub_nonneg.2 hX.1.2.1) (sub_nonneg.2 hEy)
    have h₂ := mul_nonneg (sub_nonneg.2 hyd) (sub_nonneg.2 ex1)
    simp only [sarea]
    nlinarith only [h₁, h₂]
  have hXDE := nConfig_area hmin 6 4 7
  change 8 / 73 ≤ |sarea X (1, d) E| at hXDE
  rw [abs_of_nonneg harea] at hXDE
  have hXDE' : 8 / 73 ≤ (1 - X.1) * (E.2 - d) + (d - X.2) * (1 - E.1) := by
    simp only [sarea] at hXDE
    nlinarith only [hXDE]
  exact side_two_top_area_false hb8.le hbc hc hdhalf hd1 hbf hf1 hX.1.2.1 hX.1.2.2.1 hyd
    ex1 ey1 hBCX hCXD hXDE' hDEF'

/-- `sideTwoTop_lt` for the transposed placement: the side point in the left cap `FH(0,1)`. -/
theorem sideTwoTop_lt_transposed (hN : NAnchors a h b c d f)
    (hX : InCapL f h X) (hY : InCapT d f Y) (hZ : InCapT d f Z) :
    minTriangleArea (nConfig a h b c d f X Y Z) < 4 / 73 := by
  have T := transpose_invariant a h b c d f X Y Z
  have k := sideTwoTop_lt (T.1.1 hN) (T.2.2.2.2.2.2.1.1 hX)
    ((transpose_invariant a h b c d f Y X Z).2.2.2.2.2.2.2.1.1 hY)
    ((transpose_invariant a h b c d f Z X Y).2.2.2.2.2.2.2.1.1 hZ)
  rw [T.2.2.1] at k
  exact k.1

end Claims

end Heilbronn.Nine.SixBoundarySideTwoTop
