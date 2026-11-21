module

public import Heilbronn.Ten.SixBoundary.ConvexTurns

/-!
# A nine-edge cycle with the six-contact turn directions

The two turns crossing an axis are split at that axis. The resulting
four quadrant chains have total parameter length nine.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.ConvexTurns

open scoped BigOperators

def interpolate (t : ℝ) (u v : Point) : Point :=
  ((1 - t) * u.1 + t * v.1, (1 - t) * u.2 + t * v.2)

theorem axis_cut {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) * a + t * b = 0 := by
  have hp : 0 < a - b := by linarith
  refine ⟨a / (a - b), div_pos ha hp, (div_lt_one hp).mpr (by linarith), ?_⟩
  field_simp
  ring

theorem cross_interpolate_left (t : ℝ) (u v : Point) :
    cross u (interpolate t u v) = t * cross u v := by simp [interpolate, cross]; ring

theorem cross_interpolate_right (t : ℝ) (u v : Point) :
    cross (interpolate t u v) v = (1 - t) * cross u v := by
  simp [interpolate, cross]
  ring

def cw (p : Point) : Point := (p.2, -p.1)
def half (p : Point) : Point := (-p.1, -p.2)
def ccw (p : Point) : Point := (-p.2, p.1)

theorem cross_cw (u v : Point) : cross (cw u) (cw v) = cross u v := by
  simp [cw, cross]
  ring

theorem cross_half (u v : Point) : cross (half u) (half v) = cross u v := by
  simp [half, cross]

theorem cross_ccw (u v : Point) : cross (ccw u) (ccw v) = cross u v := by
  simp [ccw, cross]
  ring

theorem travel_three (u v w z : Point) (a b c : ℝ) (p : Point → ℝ) :
    travel ![u, v, w, z] ![a, b, c] p =
      a * (p u + p v) / 2 + b * (p v + p w) / 2 + c * (p w + p z) / 2 := by
  simp [travel, Fin.sum_univ_succ, add_assoc]

theorem travel_two (u v w : Point) (a b : ℝ) (p : Point → ℝ) :
    travel ![u, v, w] ![a, b] p = a * (p u + p v) / 2 + b * (p v + p w) / 2 := by
  simp [travel, Fin.sum_univ_succ]

theorem travel_nonneg {n : ℕ} (v : Fin (n + 1) → Point) (d : Fin n → ℝ)
    (p : Point → ℝ) (hd : ∀ i, 0 < d i) (hp : ∀ i, 0 ≤ p (v i)) :
    0 ≤ travel v d p := by
  unfold travel
  exact Finset.sum_nonneg fun i _ =>
    div_nonneg (mul_nonneg (hd i).le (add_nonneg (hp i.castSucc) (hp i.succ))) (by norm_num)

/-- The directions of the nine edges starting with the lower corner chord. -/
structure NineEdgeDirections (v : Fin 9 → Point) : Prop where
  edge0 : 0 < (v 0).1 ∧ (v 0).2 < 0
  edge1 : 0 < (v 1).1 ∧ (v 1).2 = 0
  edge2 : 0 < (v 2).1 ∧ 0 < (v 2).2
  edge3 : 0 < (v 3).1 ∧ 0 < (v 3).2
  edge4 : (v 4).1 < 0 ∧ 0 < (v 4).2
  edge5 : (v 5).1 < 0 ∧ 0 < (v 5).2
  edge6 : (v 6).1 < 0 ∧ (v 6).2 < 0
  edge7 : (v 7).1 < 0 ∧ (v 7).2 < 0
  edge8 : (v 8).1 = 0 ∧ (v 8).2 < 0

/-- For this cyclic list of directions, coordinate variations bounded by two
force the least doubled area of a consecutive triangle to be at most `64/729`. -/
theorem nonagon_turn_bound {v : Fin 9 → Point} {s : ℝ} (hs : 0 < s)
    (hdir : NineEdgeDirections v)
    (hx : (∑ i, |(v i).1|) ≤ 2) (hy : (∑ i, |(v i).2|) ≤ 2)
    (hc : ∀ i, s ≤ cross (v i) (v (i + 1))) : s * 9 ^ 3 ≤ 64 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hdir
  obtain ⟨t, ht, ht1, hP⟩ := axis_cut h3.1 h4.1
  obtain ⟨r, hr, hr1, hQ⟩ := axis_cut h5.2 h6.2
  let P := interpolate t (v 3) (v 4)
  let Q := interpolate r (v 5) (v 6)
  have hPx : P.1 = 0 := hP
  have hQy : Q.2 = 0 := hQ
  have hPy : 0 < P.2 :=
    add_pos (mul_pos (sub_pos.mpr ht1) h3.2) (mul_pos ht h4.2)
  have hQx : Q.1 < 0 :=
    add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hr1) h5.1) (mul_neg_of_pos_of_neg hr h6.1)
  let V₁ : Fin 4 → Point := ![v 1, v 2, v 3, P]
  let V₂ : Fin 4 → Point := ![cw P, cw (v 4), cw (v 5), cw Q]
  let V₃ : Fin 4 → Point := ![half Q, half (v 6), half (v 7), half (v 8)]
  let V₄ : Fin 3 → Point := ![ccw (v 8), ccw (v 0), ccw (v 1)]
  let W₁ : Fin 3 → ℝ := ![1, 1, t]
  let W₂ : Fin 3 → ℝ := ![1 - t, 1, r]
  let W₃ : Fin 3 → ℝ := ![1 - r, 1, 1]
  let W₄ : Fin 2 → ℝ := ![1, 1]
  have hd₁ (i : Fin 3) : 0 < W₁ i := by
    fin_cases i
    · exact one_pos
    · exact one_pos
    · exact ht
  have hd₂ (i : Fin 3) : 0 < W₂ i := by
    fin_cases i
    · exact sub_pos.mpr ht1
    · exact one_pos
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
  have hv₂ (i : Fin 4) : 0 ≤ (V₂ i).1 ∧ 0 ≤ (V₂ i).2 ∧ 0 < (V₂ i).1 + (V₂ i).2 := by
    fin_cases i
    · exact ⟨hPy.le, neg_nonneg.mpr hPx.le, add_pos_of_pos_of_nonneg hPy (neg_nonneg.mpr hPx.le)⟩
    · exact ⟨h4.2.le, neg_nonneg.mpr h4.1.le, add_pos h4.2 (neg_pos.mpr h4.1)⟩
    · exact ⟨h5.2.le, neg_nonneg.mpr h5.1.le, add_pos h5.2 (neg_pos.mpr h5.1)⟩
    · exact ⟨hQy.ge, neg_nonneg.mpr hQx.le, add_pos_of_nonneg_of_pos hQy.ge (neg_pos.mpr hQx)⟩
  have hv₃ (i : Fin 4) : 0 ≤ (V₃ i).1 ∧ 0 ≤ (V₃ i).2 ∧ 0 < (V₃ i).1 + (V₃ i).2 := by
    fin_cases i
    · exact ⟨neg_nonneg.mpr hQx.le, neg_nonneg.mpr hQy.le,
        add_pos_of_pos_of_nonneg (neg_pos.mpr hQx) (neg_nonneg.mpr hQy.le)⟩
    · exact ⟨neg_nonneg.mpr h6.1.le, neg_nonneg.mpr h6.2.le,
        add_pos (neg_pos.mpr h6.1) (neg_pos.mpr h6.2)⟩
    · exact ⟨neg_nonneg.mpr h7.1.le, neg_nonneg.mpr h7.2.le,
        add_pos (neg_pos.mpr h7.1) (neg_pos.mpr h7.2)⟩
    · exact ⟨neg_nonneg.mpr h8.1.le, neg_nonneg.mpr h8.2.le,
        add_pos_of_nonneg_of_pos (neg_nonneg.mpr h8.1.le) (neg_pos.mpr h8.2)⟩
  have hv₄ (i : Fin 3) : 0 ≤ (V₄ i).1 ∧ 0 ≤ (V₄ i).2 ∧ 0 < (V₄ i).1 + (V₄ i).2 := by
    fin_cases i
    · exact ⟨neg_nonneg.mpr h8.2.le, h8.1.ge,
        add_pos_of_pos_of_nonneg (neg_pos.mpr h8.2) h8.1.ge⟩
    · exact ⟨neg_nonneg.mpr h0.2.le, h0.1.le, add_pos (neg_pos.mpr h0.2) h0.1⟩
    · exact ⟨neg_nonneg.mpr h1.2.le, h1.1.le,
        add_pos_of_nonneg_of_pos (neg_nonneg.mpr h1.2.le) h1.1⟩
  have hc₁ (i : Fin 3) : W₁ i * s ≤ cross (V₁ i.castSucc) (V₁ i.succ) := by
    fin_cases i
    · change 1 * s ≤ cross (v 1) (v 2)
      rw [one_mul]
      exact hc 1
    · change 1 * s ≤ cross (v 2) (v 3)
      rw [one_mul]
      exact hc 2
    · change t * s ≤ cross (v 3) (interpolate t (v 3) (v 4))
      rw [cross_interpolate_left]
      exact mul_le_mul_of_nonneg_left (hc 3) ht.le
  have hc₂ (i : Fin 3) : W₂ i * s ≤ cross (V₂ i.castSucc) (V₂ i.succ) := by
    fin_cases i
    · change (1 - t) * s ≤ cross (cw (interpolate t (v 3) (v 4))) (cw (v 4))
      rw [cross_cw, cross_interpolate_right]
      exact mul_le_mul_of_nonneg_left (hc 3) (sub_nonneg.mpr ht1.le)
    · change 1 * s ≤ cross (cw (v 4)) (cw (v 5))
      rw [one_mul, cross_cw]
      exact hc 4
    · change r * s ≤ cross (cw (v 5)) (cw (interpolate r (v 5) (v 6)))
      rw [cross_cw, cross_interpolate_left]
      exact mul_le_mul_of_nonneg_left (hc 5) hr.le
  have hc₃ (i : Fin 3) : W₃ i * s ≤ cross (V₃ i.castSucc) (V₃ i.succ) := by
    fin_cases i
    · change (1 - r) * s ≤ cross (half (interpolate r (v 5) (v 6))) (half (v 6))
      rw [cross_half, cross_interpolate_right]
      exact mul_le_mul_of_nonneg_left (hc 5) (sub_nonneg.mpr hr1.le)
    · change 1 * s ≤ cross (half (v 6)) (half (v 7))
      rw [one_mul, cross_half]
      exact hc 6
    · change 1 * s ≤ cross (half (v 7)) (half (v 8))
      rw [one_mul, cross_half]
      exact hc 7
  have hc₄ (i : Fin 2) : W₄ i * s ≤ cross (V₄ i.castSucc) (V₄ i.succ) := by
    fin_cases i
    · change 1 * s ≤ cross (ccw (v 8)) (ccw (v 0))
      rw [one_mul, cross_ccw]
      exact hc 8
    · change 1 * s ≤ cross (ccw (v 0)) (ccw (v 1))
      rw [one_mul, cross_ccw]
      exact hc 0
  have H₁ := quadrant V₁ W₁ hs hd₁ hv₁ h1.2 hPx hc₁
  have H₂ := quadrant V₂ W₂ hs hd₂ hv₂ (show -P.1 = 0 by rw [hPx, neg_zero]) hQy hc₂
  have H₃ := quadrant V₃ W₃ hs hd₃ hv₃
    (show -Q.2 = 0 by rw [hQy, neg_zero]) (show -(v 8).1 = 0 by rw [h8.1, neg_zero]) hc₃
  have H₄ := quadrant V₄ W₄ hs hd₄ hv₄ h8.1 (show -(v 1).2 = 0 by rw [h1.2, neg_zero]) hc₄
  let D : Fin 4 → ℝ := ![∑ i, W₁ i, ∑ i, W₂ i, ∑ i, W₃ i, ∑ i, W₄ i]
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
    · change 0 ≤ ∑ j, W₁ j
      exact Finset.sum_nonneg fun j _ => (hd₁ j).le
    · change 0 ≤ ∑ j, W₂ j
      exact Finset.sum_nonneg fun j _ => (hd₂ j).le
    · change 0 ≤ ∑ j, W₃ j
      exact Finset.sum_nonneg fun j _ => (hd₃ j).le
    · change 0 ≤ ∑ j, W₄ j
      exact Finset.sum_nonneg fun j _ => (hd₄ j).le
  have hsumD : (∑ i, D i) = 9 := by
    simp [D, W₁, W₂, W₃, W₄, Fin.sum_univ_succ]
    ring
  have hbudgetX : (∑ i, X i) ≤ 2 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, X] at hx ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at hx ⊢
    change travel V₁ W₁ Prod.fst +
      (travel V₂ W₂ Prod.snd + (travel V₃ W₃ Prod.fst + travel V₄ W₄ Prod.snd)) ≤ 2
    dsimp only [V₁, V₂, V₃, V₄, W₁, W₂, W₃, W₄]
    rw [travel_three, travel_three, travel_three, travel_two]
    simp only [cw, half, ccw, hPx, h8.1, neg_zero, add_zero, zero_add, one_mul]
    have hmix : Q.1 = (1 - r) * (v 5).1 + r * (v 6).1 := rfl
    rw [hmix]
    have ha : t * (v 3).1 + (1 - t) * (-(v 4).1) ≤ (v 3).1 - (v 4).1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht1.le) h3.1.le,
        mul_nonneg ht.le (neg_nonneg.mpr h4.1.le)]
    have hbx :
        (v 0).1 + ((v 1).1 + ((v 2).1 + ((v 3).1 +
        (-(v 4).1 + (-(v 5).1 + (-(v 6).1 + (-(v 7).1 + 0))))))) ≤ 2 := by
      simpa [Fin.sum_univ_succ, abs_of_pos h0.1, abs_of_pos h1.1, abs_of_pos h2.1,
        abs_of_pos h3.1, abs_of_neg h4.1, abs_of_neg h5.1, abs_of_neg h6.1,
        abs_of_neg h7.1, h8.1] using hx
    nlinarith only [ha, hbx]
  have hbudgetY : (∑ i, Y i) ≤ 2 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Y]
    change travel V₁ W₁ Prod.snd +
      (travel V₂ W₂ Prod.fst + (travel V₃ W₃ Prod.snd + travel V₄ W₄ Prod.fst)) ≤ 2
    dsimp only [V₁, V₂, V₃, V₄, W₁, W₂, W₃, W₄]
    rw [travel_three, travel_three, travel_three, travel_two]
    simp only [cw, half, ccw, hQy, h1.2, neg_zero, add_zero, zero_add, one_mul]
    have hmix : P.2 = (1 - t) * (v 3).2 + t * (v 4).2 := rfl
    rw [hmix]
    have ha : r * (v 5).2 + (1 - r) * (-(v 6).2) ≤ (v 5).2 - (v 6).2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr1.le) h5.2.le,
        mul_nonneg hr.le (neg_nonneg.mpr h6.2.le)]
    have hby :
        -(v 0).2 + (0 + ((v 2).2 + ((v 3).2 +
        ((v 4).2 + ((v 5).2 + (-(v 6).2 + (-(v 7).2 + -(v 8).2))))))) ≤ 2 := by
      simpa [Fin.sum_univ_succ, abs_of_neg h0.2, h1.2, abs_of_pos h2.2, abs_of_pos h3.2,
        abs_of_pos h4.2, abs_of_pos h5.2, abs_of_neg h6.2, abs_of_neg h7.2, abs_of_neg h8.2] using hy
    nlinarith only [ha, hby]
  have hlocal (i : Fin 4) : s * D i ^ 3 ≤ X i * Y i * 4 := by
    fin_cases i
    · change s * (∑ j, W₁ j) ^ 3 ≤ travel V₁ W₁ Prod.fst * travel V₁ W₁ Prod.snd * 4
      linarith only [H₁]
    · change s * (∑ j, W₂ j) ^ 3 ≤ travel V₂ W₂ Prod.snd * travel V₂ W₂ Prod.fst * 4
      linarith only [H₂]
    · change s * (∑ j, W₃ j) ^ 3 ≤ travel V₃ W₃ Prod.fst * travel V₃ W₃ Prod.snd * 4
      linarith only [H₃]
    · change s * (∑ j, W₄ j) ^ 3 ≤ travel V₄ W₄ Prod.snd * travel V₄ W₄ Prod.fst * 4
      linarith only [H₄]
  have hcub := cubic_sum_le D X Y (fun _ => 4) hs hD hX hY (fun _ => by norm_num) hlocal
  rw [hsumD, show (∑ _ : Fin 4, (4 : ℝ)) = 16 by norm_num] at hcub
  have hprod : (∑ i, X i) * (∑ i, Y i) ≤ (2 : ℝ) * 2 :=
    mul_le_mul hbudgetX hbudgetY (Finset.sum_nonneg fun i _ => hY i) (by norm_num)
  linarith only [hcub, hprod]

end Heilbronn.Ten.SixBoundary.ConvexTurns
