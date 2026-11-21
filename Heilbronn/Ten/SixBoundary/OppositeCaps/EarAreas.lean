module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.Ears

/-! The numerical ear ceilings used by the opposite-side scalar tables. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open scoped BigOperators

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "ear" => earArea a h b c e f X

theorem Placement.ear_area_lt (p : Placement a h b c e f X)
    (hr : (X 2).1 < 1) (hk : (X 3).2 < 1) (i : Fin 8) : ear i < 57/100 := by
  by_contra! hb
  let w (j : Fin 8) : ℝ := if j=i then 829/1000 else 45301/100000
  have hw (j : Fin 8) : 0 ≤ w j := by unfold w; split_ifs <;> norm_num
  have hl (j : Fin 8) : (w j)^3 ≤ ear j := by
    unfold w
    split_ifs with h
    · subst j
      nlinarith only [hb]
    · nlinarith only [p.ear_clearance j]
  have h := p.ear_weights hr hk w hw hl
  have hs : (∑ j, w j) = 400007/100000 := by fin_cases i <;> norm_num [w,Fin.sum_univ_succ]
  rw [hs] at h
  norm_num at h

theorem Placement.other_ear_area_lt (p : Placement a h b c e f X)
    (hr : (X 2).1 < 1) (hk : (X 3).2 < 1) {i j : Fin 8} (hij : i ≠ j)
    (hocc : 279/1000 ≤ ear i) : ear j < 249/1000 := by
  by_contra! hb
  let w (k : Fin 8) : ℝ := if k=i then 653/1000 else if k=j then 629/1000 else 45301/100000
  have hw (k : Fin 8) : 0 ≤ w k := by unfold w; split_ifs <;> norm_num
  have hl (k : Fin 8) : (w k)^3 ≤ ear k := by
    unfold w
    split_ifs with h h'
    · subst k
      nlinarith only [hocc]
    · subst k
      nlinarith only [hb]
    · nlinarith only [p.ear_clearance k]
  have h := p.ear_weights hr hk w hw hl
  have hs : (∑ k, w k) = 400006/100000 := by
    fin_cases i <;> fin_cases j <;>
      first | (exfalso; exact hij rfl) | norm_num [w,Fin.sum_univ_succ]
  rw [hs] at h
  norm_num at h

private theorem cube_shift_sum {α : Type} (t : Finset α) (c : ℝ) (z : α → ℝ)
    (hc : 0 ≤ c) (hz : ∀ j ∈ t, 0 ≤ z j) :
    (∑ j ∈ t, (c+z j)^3) ≤ (c+∑ j ∈ t, z j)^3 + ((t.card : ℝ)-1)*c^3 := by
  classical
  induction t using Finset.induction_on with
  | empty => norm_num
  | @insert j t hj ih =>
    have hz₀ : 0 ≤ z j := hz j (Finset.mem_insert_self _ _)
    have hz₁ : ∀ k ∈ t, 0 ≤ z k := fun k hk => hz k (Finset.mem_insert_of_mem hk)
    let y := ∑ k ∈ t, z k
    have hy : 0 ≤ y := Finset.sum_nonneg hz₁
    have hb : (c+z j)^3+(c+y)^3 ≤ (c+z j+y)^3+c^3 := by
      nlinarith only [mul_nonneg (mul_nonneg hz₀ hy) (show 0 ≤ 2*c+z j+y by positivity)]
    rw [Finset.sum_insert hj,Finset.sum_insert hj,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
    dsimp only [y] at hb
    linarith only [ih hz₁,hb]

/-- The cubic-root budget bounds the sum of the eight actual doubled ear areas. -/
theorem Placement.sum_ear_areas_lt (p : Placement a h b c e f X)
    (hr : (X 2).1 < 1) (hk : (X 3).2 < 1) : (∑ i, ear i) < 1221/1000 := by
  let w (i : Fin 8) := (ear i)^(1/3:ℝ)
  have hw (i : Fin 8) : 0 ≤ w i := Real.rpow_nonneg (p.ear_pos i).le _
  have hc (i : Fin 8) : (w i)^3 = ear i := by
    dsimp only [w]
    rw [← Real.rpow_natCast,← Real.rpow_mul (p.ear_pos i).le]
    norm_num
  have h := p.ear_weights hr hk w hw (fun i => (hc i).le)
  let z (i : Fin 8) := w i - 453/1000
  have hzn (i : Fin 8) : 0 ≤ z i := by
    apply sub_nonneg.mpr
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (hw i)
    rw [hc i]
    nlinarith only [p.ear_clearance i]
  have hz : (∑ i, z i) ≤ 376/1000 := by
    have hsum : (∑ i, z i) = (∑ i, w i) - 8*(453/1000) := by
      norm_num [z,Finset.sum_sub_distrib]
    linarith only [hsum,h]
  have hu := cube_shift_sum (Finset.univ : Finset (Fin 8)) (453/1000) z (by norm_num)
    (fun j _ => hzn j)
  have he : (∑ i, ear i) = ∑ i, (453/1000+z i)^3 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show 453/1000+z i = w i by dsimp [z]; ring, hc]
  have hp := pow_le_pow_left₀
    (add_nonneg (by norm_num : (0:ℝ)≤453/1000) (Finset.sum_nonneg fun i _ => hzn i))
    (show 453/1000+(∑ i, z i) ≤ 829/1000 by linarith only [hz]) 3
  norm_num at hu
  nlinarith only [he,hu,hp]

end Heilbronn.Ten.SixBoundary.OppositeCaps
