module

public import Heilbronn.Ten.SixBoundary.Nonagon

/-! The four quadrant chains of the actual two-side-cap octagon. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.ConvexTurns

open scoped BigOperators

/-- The directions of the eight edges starting with the lower corner chord. -/
structure EightEdgeDirections (v : Fin 8 → Point) : Prop where
  edge0 : 0 < (v 0).1 ∧ (v 0).2 < 0
  edge1 : 0 < (v 1).1 ∧ (v 1).2 = 0
  edge2 : 0 < (v 2).1 ∧ 0 < (v 2).2
  edge3 : 0 < (v 3).1 ∧ 0 < (v 3).2
  edge4 : (v 4).1 < 0 ∧ 0 < (v 4).2
  edge5 : (v 5).1 < 0 ∧ (v 5).2 < 0
  edge6 : (v 6).1 < 0 ∧ (v 6).2 < 0
  edge7 : (v 7).1 = 0 ∧ (v 7).2 < 0

/-- The sum of the cube roots of the eight turns, with coordinate
variation at most two in each direction. -/
theorem octagon_turn_sum {v : Fin 8 → Point} (weights : Fin 8 → ℝ)
    (hdir : EightEdgeDirections v)
    (hx : (∑ i, |(v i).1|) ≤ 2) (hy : (∑ i, |(v i).2|) ≤ 2)
    (hw : ∀ i, 0 ≤ weights i)
    (hc : ∀ i, (weights i)^3 ≤ cross (v i) (v (i + 1))) : (∑ i, weights i) ≤ 4 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hdir
  obtain ⟨t, ht, ht1, hP⟩ := axis_cut h3.1 h4.1
  obtain ⟨r, hr, hr1, hQ⟩ := axis_cut h4.2 h5.2
  let P := interpolate t (v 3) (v 4)
  let Q := interpolate r (v 4) (v 5)
  have hPx : P.1 = 0 := hP
  have hQy : Q.2 = 0 := hQ
  have hPy : 0 < P.2 :=
    add_pos (mul_pos (sub_pos.mpr ht1) h3.2) (mul_pos ht h4.2)
  have hQx : Q.1 < 0 :=
    add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hr1) h4.1) (mul_neg_of_pos_of_neg hr h5.1)
  let V₁ : Fin 4 → Point := ![v 1, v 2, v 3, P]
  let V₂ : Fin 3 → Point := ![cw P, cw (v 4), cw Q]
  let V₃ : Fin 4 → Point := ![half Q, half (v 5), half (v 6), half (v 7)]
  let V₄ : Fin 3 → Point := ![ccw (v 7), ccw (v 0), ccw (v 1)]
  let W₁ : Fin 3 → ℝ := ![1, 1, t]
  let W₂ : Fin 2 → ℝ := ![1 - t, r]
  let W₃ : Fin 3 → ℝ := ![1 - r, 1, 1]
  let W₄ : Fin 2 → ℝ := ![1, 1]
  have hd₁ (i : Fin 3) : 0 < W₁ i := by
    fin_cases i
    · exact one_pos
    · exact one_pos
    · exact ht
  have hd₂ (i : Fin 2) : 0 < W₂ i := by
    fin_cases i
    · exact sub_pos.mpr ht1
    · exact hr
  have hd₃ (i : Fin 3) : 0 < W₃ i := by
    fin_cases i
    · exact sub_pos.mpr hr1
    · exact one_pos
    · exact one_pos
  have hd₄ (i : Fin 2) : 0 < W₄ i := by fin_cases i <;> exact one_pos
  have hv₁ (i : Fin 4) : 0 ≤ (V₁ i).1 ∧ 0 ≤ (V₁ i).2 ∧ 0 < (V₁ i).1 + (V₁ i).2 := by
    fin_cases i
    · exact ⟨h1.1.le, h1.2.ge, add_pos_of_pos_of_nonneg h1.1 h1.2.ge⟩
    · exact ⟨h2.1.le, h2.2.le, add_pos h2.1 h2.2⟩
    · exact ⟨h3.1.le, h3.2.le, add_pos h3.1 h3.2⟩
    · exact ⟨hPx.ge, hPy.le, add_pos_of_nonneg_of_pos hPx.ge hPy⟩
  have hv₂ (i : Fin 3) : 0 ≤ (V₂ i).1 ∧ 0 ≤ (V₂ i).2 ∧ 0 < (V₂ i).1 + (V₂ i).2 := by
    fin_cases i
    · exact ⟨hPy.le, neg_nonneg.mpr hPx.le, add_pos_of_pos_of_nonneg hPy (neg_nonneg.mpr hPx.le)⟩
    · exact ⟨h4.2.le, neg_nonneg.mpr h4.1.le, add_pos h4.2 (neg_pos.mpr h4.1)⟩
    · exact ⟨hQy.ge, neg_nonneg.mpr hQx.le, add_pos_of_nonneg_of_pos hQy.ge (neg_pos.mpr hQx)⟩
  have hv₃ (i : Fin 4) : 0 ≤ (V₃ i).1 ∧ 0 ≤ (V₃ i).2 ∧ 0 < (V₃ i).1 + (V₃ i).2 := by
    fin_cases i
    · exact ⟨neg_nonneg.mpr hQx.le, neg_nonneg.mpr hQy.le,
        add_pos_of_pos_of_nonneg (neg_pos.mpr hQx) (neg_nonneg.mpr hQy.le)⟩
    · exact ⟨neg_nonneg.mpr h5.1.le, neg_nonneg.mpr h5.2.le,
        add_pos (neg_pos.mpr h5.1) (neg_pos.mpr h5.2)⟩
    · exact ⟨neg_nonneg.mpr h6.1.le, neg_nonneg.mpr h6.2.le,
        add_pos (neg_pos.mpr h6.1) (neg_pos.mpr h6.2)⟩
    · exact ⟨neg_nonneg.mpr h7.1.le, neg_nonneg.mpr h7.2.le,
        add_pos_of_nonneg_of_pos (neg_nonneg.mpr h7.1.le) (neg_pos.mpr h7.2)⟩
  have hv₄ (i : Fin 3) : 0 ≤ (V₄ i).1 ∧ 0 ≤ (V₄ i).2 ∧ 0 < (V₄ i).1 + (V₄ i).2 := by
    fin_cases i
    · exact ⟨neg_nonneg.mpr h7.2.le, h7.1.ge,
        add_pos_of_pos_of_nonneg (neg_pos.mpr h7.2) h7.1.ge⟩
    · exact ⟨neg_nonneg.mpr h0.2.le, h0.1.le, add_pos (neg_pos.mpr h0.2) h0.1⟩
    · exact ⟨neg_nonneg.mpr h1.2.le, h1.1.le,
        add_pos_of_nonneg_of_pos (neg_nonneg.mpr h1.2.le) h1.1⟩
  let A₁ : Fin 3 → ℝ := ![weights 1, weights 2, weights 3]
  let A₂ : Fin 2 → ℝ := ![weights 3, weights 4]
  let A₃ : Fin 3 → ℝ := ![weights 4, weights 5, weights 6]
  let A₄ : Fin 2 → ℝ := ![weights 7, weights 0]
  have hA₁ (i : Fin 3) : 0 ≤ A₁ i := by fin_cases i <;> apply hw
  have hA₂ (i : Fin 2) : 0 ≤ A₂ i := by fin_cases i <;> apply hw
  have hA₃ (i : Fin 3) : 0 ≤ A₃ i := by fin_cases i <;> apply hw
  have hA₄ (i : Fin 2) : 0 ≤ A₄ i := by fin_cases i <;> apply hw
  have hc₁ (i : Fin 3) : W₁ i * 1 * (A₁ i)^3 ≤ cross (V₁ i.castSucc) (V₁ i.succ) := by
    fin_cases i
    · change 1 * 1 * (weights 1)^3 ≤ cross (v 1) (v 2)
      simpa only [one_mul, show (1:Fin 8)+1 = 2 by decide] using hc 1
    · change 1 * 1 * (weights 2)^3 ≤ cross (v 2) (v 3)
      simpa only [one_mul, show (2:Fin 8)+1 = 3 by decide] using hc 2
    · change t * 1 * (weights 3)^3 ≤ cross (v 3) (interpolate t (v 3) (v 4))
      rw [mul_one,cross_interpolate_left]
      exact mul_le_mul_of_nonneg_left (hc 3) ht.le
  have hc₂ (i : Fin 2) : W₂ i * 1 * (A₂ i)^3 ≤ cross (V₂ i.castSucc) (V₂ i.succ) := by
    fin_cases i
    · change (1 - t) * 1 * (weights 3)^3 ≤ cross (cw P) (cw (v 4))
      rw [mul_one, cross_cw, cross_interpolate_right]
      exact mul_le_mul_of_nonneg_left (hc 3) (sub_nonneg.mpr ht1.le)
    · change r * 1 * (weights 4)^3 ≤ cross (cw (v 4)) (cw Q)
      rw [mul_one, cross_cw, cross_interpolate_left]
      exact mul_le_mul_of_nonneg_left (hc 4) hr.le
  have hc₃ (i : Fin 3) : W₃ i * 1 * (A₃ i)^3 ≤ cross (V₃ i.castSucc) (V₃ i.succ) := by
    fin_cases i
    · change (1 - r) * 1 * (weights 4)^3 ≤ cross (half Q) (half (v 5))
      rw [mul_one, cross_half, cross_interpolate_right]
      exact mul_le_mul_of_nonneg_left (hc 4) (sub_nonneg.mpr hr1.le)
    · change 1 * 1 * (weights 5)^3 ≤ cross (half (v 5)) (half (v 6))
      rw [one_mul,one_mul,cross_half]
      exact hc 5
    · change 1 * 1 * (weights 6)^3 ≤ cross (half (v 6)) (half (v 7))
      rw [one_mul,one_mul,cross_half]
      exact hc 6
  have hc₄ (i : Fin 2) : W₄ i * 1 * (A₄ i)^3 ≤ cross (V₄ i.castSucc) (V₄ i.succ) := by
    fin_cases i
    · change 1 * 1 * (weights 7)^3 ≤ cross (ccw (v 7)) (ccw (v 0))
      rw [one_mul,one_mul,cross_ccw]
      exact hc 7
    · change 1 * 1 * (weights 0)^3 ≤ cross (ccw (v 0)) (ccw (v 1))
      rw [one_mul,one_mul,cross_ccw]
      exact hc 0
  have H₁ := quadrant_weighted V₁ W₁ A₁ one_pos hd₁ hA₁ hv₁ h1.2 hPx hc₁
  have H₂ := quadrant_weighted V₂ W₂ A₂ one_pos hd₂ hA₂ hv₂
    (show -P.1 = 0 by rw [hPx, neg_zero]) hQy hc₂
  have H₃ := quadrant_weighted V₃ W₃ A₃ one_pos hd₃ hA₃ hv₃
    (show -Q.2 = 0 by rw [hQy, neg_zero]) (show -(v 7).1 = 0 by rw [h7.1,neg_zero]) hc₃
  have H₄ := quadrant_weighted V₄ W₄ A₄ one_pos hd₄ hA₄ hv₄
    h7.1 (show -(v 1).2 = 0 by rw [h1.2,neg_zero]) hc₄
  let D : Fin 4 → ℝ := ![∑ i, W₁ i * A₁ i, ∑ i, W₂ i * A₂ i, ∑ i, W₃ i * A₃ i, ∑ i, W₄ i * A₄ i]
  let X : Fin 4 → ℝ := ![travel V₁ W₁ Prod.fst, travel V₂ W₂ Prod.snd,
    travel V₃ W₃ Prod.fst, travel V₄ W₄ Prod.snd]
  let Y : Fin 4 → ℝ := ![travel V₁ W₁ Prod.snd, travel V₂ W₂ Prod.fst,
    travel V₃ W₃ Prod.snd, travel V₄ W₄ Prod.fst]
  have hX (i : Fin 4) : 0 ≤ X i := by
    fin_cases i
    · exact travel_nonneg V₁ W₁ Prod.fst hd₁ fun j => (hv₁ j).1
    · exact travel_nonneg V₂ W₂ Prod.snd hd₂ fun j => (hv₂ j).2.1
    · exact travel_nonneg V₃ W₃ Prod.fst hd₃ fun j => (hv₃ j).1
    · exact travel_nonneg V₄ W₄ Prod.snd hd₄ fun j => (hv₄ j).2.1
  have hY (i : Fin 4) : 0 ≤ Y i := by
    fin_cases i
    · exact travel_nonneg V₁ W₁ Prod.snd hd₁ fun j => (hv₁ j).2.1
    · exact travel_nonneg V₂ W₂ Prod.fst hd₂ fun j => (hv₂ j).1
    · exact travel_nonneg V₃ W₃ Prod.snd hd₃ fun j => (hv₃ j).2.1
    · exact travel_nonneg V₄ W₄ Prod.fst hd₄ fun j => (hv₄ j).1
  have hD (i : Fin 4) : 0 ≤ D i := by
    fin_cases i
    · change 0 ≤ ∑ j, W₁ j * A₁ j
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hd₁ j).le (hA₁ j)
    · change 0 ≤ ∑ j, W₂ j * A₂ j
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hd₂ j).le (hA₂ j)
    · change 0 ≤ ∑ j, W₃ j * A₃ j
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hd₃ j).le (hA₃ j)
    · change 0 ≤ ∑ j, W₄ j * A₄ j
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hd₄ j).le (hA₄ j)
  have hsumD : (∑ i, D i) = ∑ i, weights i := by
    simp [D,W₁,W₂,W₃,W₄,A₁,A₂,A₃,A₄,Fin.sum_univ_succ]
    ring
  have hbudgetX : (∑ i, X i) ≤ 2 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, X] at hx ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at hx ⊢
    change travel V₁ W₁ Prod.fst +
      (travel V₂ W₂ Prod.snd + (travel V₃ W₃ Prod.fst + travel V₄ W₄ Prod.snd)) ≤ 2
    dsimp only [V₁, V₂, V₃, V₄, W₁, W₂, W₃, W₄]
    rw [travel_three, travel_two, travel_three, travel_two]
    simp only [cw, half, ccw, hPx, h7.1, neg_zero, add_zero, zero_add, one_mul]
    have hmix : Q.1 = (1 - r) * (v 4).1 + r * (v 5).1 := rfl
    rw [hmix]
    have ha : t * (v 3).1 + (1 - t) * (-(v 4).1) ≤ (v 3).1 - (v 4).1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht1.le) h3.1.le,
        mul_nonneg ht.le (neg_nonneg.mpr h4.1.le)]
    have hbx :
        (v 0).1 + ((v 1).1 + ((v 2).1 + ((v 3).1 +
        (-(v 4).1 + (-(v 5).1 + (-(v 6).1 + 0)))))) ≤ 2 := by
      simpa [Fin.sum_univ_succ, abs_of_pos h0.1, abs_of_pos h1.1, abs_of_pos h2.1,
        abs_of_pos h3.1, abs_of_neg h4.1, abs_of_neg h5.1,
        abs_of_neg h6.1, h7.1] using hx
    nlinarith only [ha, hbx]
  have hbudgetY : (∑ i, Y i) ≤ 2 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Y]
    change travel V₁ W₁ Prod.snd +
      (travel V₂ W₂ Prod.fst + (travel V₃ W₃ Prod.snd + travel V₄ W₄ Prod.fst)) ≤ 2
    dsimp only [V₁, V₂, V₃, V₄, W₁, W₂, W₃, W₄]
    rw [travel_three, travel_two, travel_three, travel_two]
    simp only [cw, half, ccw, hQy, h1.2, neg_zero, add_zero, zero_add, one_mul]
    have hmix : P.2 = (1 - t) * (v 3).2 + t * (v 4).2 := rfl
    rw [hmix]
    have ha : r * (v 4).2 + (1 - r) * (-(v 5).2) ≤ (v 4).2 - (v 5).2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr1.le) h4.2.le,
        mul_nonneg hr.le (neg_nonneg.mpr h5.2.le)]
    have hby :
        -(v 0).2 + (0 + ((v 2).2 + ((v 3).2 +
        ((v 4).2 + (-(v 5).2 + (-(v 6).2 + -(v 7).2)))))) ≤ 2 := by
      simpa [Fin.sum_univ_succ, abs_of_neg h0.2, h1.2, abs_of_pos h2.2, abs_of_pos h3.2,
        abs_of_pos h4.2, abs_of_neg h5.2, abs_of_neg h6.2, abs_of_neg h7.2] using hy
    nlinarith only [ha, hby]
  have hlocal (i : Fin 4) : 1 * D i ^ 3 ≤ X i * Y i * 4 := by
    fin_cases i
    · change 1 * (∑ j, W₁ j * A₁ j) ^ 3 ≤ travel V₁ W₁ Prod.fst * travel V₁ W₁ Prod.snd * 4
      linarith only [H₁]
    · change 1 * (∑ j, W₂ j * A₂ j) ^ 3 ≤ travel V₂ W₂ Prod.snd * travel V₂ W₂ Prod.fst * 4
      linarith only [H₂]
    · change 1 * (∑ j, W₃ j * A₃ j) ^ 3 ≤ travel V₃ W₃ Prod.fst * travel V₃ W₃ Prod.snd * 4
      linarith only [H₃]
    · change 1 * (∑ j, W₄ j * A₄ j) ^ 3 ≤ travel V₄ W₄ Prod.snd * travel V₄ W₄ Prod.fst * 4
      linarith only [H₄]
  have hcub := cubic_sum_le D X Y (fun _ => 4) one_pos hD hX hY (fun _ => by norm_num) hlocal
  rw [hsumD, show (∑ _ : Fin 4, (4 : ℝ)) = 16 by norm_num] at hcub
  have hprod : (∑ i, X i) * (∑ i, Y i) ≤ (2 : ℝ) * 2 :=
    mul_le_mul hbudgetX hbudgetY (Finset.sum_nonneg fun i _ => hY i) (by norm_num)
  have hfinal : (∑ i, weights i)^3 ≤ (4:ℝ)^3 := by nlinarith only [hcub,hprod]
  exact le_of_pow_le_pow_left₀ (by decide) (by norm_num) hfinal

end Heilbronn.Ten.SixBoundary.ConvexTurns
