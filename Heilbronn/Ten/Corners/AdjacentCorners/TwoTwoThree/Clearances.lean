module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Evaluation

/-!
# Signed triangle clearances of the eight actual core labels
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Cert Cert.Expr Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)

/-- The order of the actual core labels used in the coefficient tables. -/
def coreLabels (p : Fin 10) (r : Fin 3 → Fin 10) (j k x : Fin 3) : Fin 8 → Fin 10 :=
  ![0, 2, 3, r j, r k, 1, p, r x]

theorem coreLabels_injective {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R) :
    Function.Injective (coreLabels p r j k x) := by
  rw [← List.nodup_ofFn]
  simp only [coreLabels, List.ofFn_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil]
  have lp := F.left_ne
  have hj := F.right_ne j
  have hk := F.right_ne k
  have hx := F.right_ne x
  have jk := F.right_inj.ne S.hbne
  have jx := F.right_inj.ne S.hxne
  have kx := F.right_inj.ne S.fxne
  refine ⟨⟨by decide, by decide, hj.1.symm, hk.1.symm, by decide, lp.1.symm, hx.1.symm⟩,
    ⟨by decide, hj.2.2.1.symm, hk.2.2.1.symm, by decide, lp.2.2.1.symm, hx.2.2.1.symm⟩,
    ⟨hj.2.2.2.1.symm, hk.2.2.2.1.symm, by decide, lp.2.2.2.symm, hx.2.2.2.1.symm⟩,
    ⟨jk, hj.2.1, hj.2.2.2.2, jx⟩, ⟨hk.2.1, hk.2.2.2.2, kx⟩,
    ⟨lp.2.1.symm, hx.2.1.symm⟩, hx.2.2.2.2.symm, not_false, trivial⟩

theorem coreVertices_eq {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (j k x : Fin 3) (i : Fin 8) :
    vertices b l (P (r j)) (P (r k)) (P p) (P (r x)) i = P (coreLabels p r j k x i) := by
  fin_cases i
  exacts [F.d_eq.symm, F.e_eq.symm, F.b_eq.symm, rfl, rfl, F.c_eq.symm, rfl, rfl]

theorem core_clearance {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (j k x : Fin 3) (forward : Bool) (i a m : Fin 8)
    (hp : 0 < (if forward then sarea (vertices b l (P (r j)) (P (r k)) (P p) (P (r x)) i)
      (vertices b l (P (r j)) (P (r k)) (P p) (P (r x)) a)
      (vertices b l (P (r j)) (P (r k)) (P p) (P (r x)) m)
    else -sarea (vertices b l (P (r j)) (P (r k)) (P p) (P (r x)) i)
      (vertices b l (P (r j)) (P (r k)) (P p) (P (r x)) a)
      (vertices b l (P (r j)) (P (r k)) (P p) (P (r x)) m))) :
    0 ≤ (triFactor forward i a m 1).eval (unitCoordinates (raw b l (P (r j)) (P (r k)) (P p) (P (r x)))) := by
  rw [eval_triFactor]
  simp only [coreVertices_eq F] at hp ⊢
  cases forward
  · simp only [Bool.false_eq_true, ite_false, Rat.cast_one, one_mul] at hp ⊢
    rw [← sarea_swap₁₂] at hp ⊢
    exact sub_nonneg.mpr (positive_clearance F.floor _ _ _ hp)
  · simp only [ite_true, Rat.cast_one, one_mul] at hp ⊢
    exact sub_nonneg.mpr (positive_clearance F.floor _ _ _ hp)

theorem core_ne {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R)
    (i a m : Fin 8) (hi : i ≠ a) (ha : a ≠ m) (hm : i ≠ m) :
    sarea (vertices b l (P (r j)) (P (r k)) (P p) (P (r x)) i)
      (vertices b l (P (r j)) (P (r k)) (P p) (P (r x)) a)
      (vertices b l (P (r j)) (P (r k)) (P p) (P (r x)) m) ≠ 0 := by
  simp only [coreVertices_eq F]
  have inj := coreLabels_injective F S
  exact sarea_ne_zero_of_min_pos (lt_of_lt_of_le (by norm_num) F.floor) _ _ _
    (inj.ne hi) (inj.ne ha) (inj.ne hm)

theorem subdivision_clearance {n : ℕ} {P : Fin n → Point} (h : 93 / 2000 ≤ minTriangleArea P)
    (a b c x : Fin n) (hx : InTriangle (P x) (P a) (P b) (P c)) :
    3 * σ ≤ sarea (P a) (P b) (P c) := by
  have ha := positive_clearance h a b x hx.1
  have hb := positive_clearance h b c x hx.2.1
  have hc := positive_clearance h c a x hx.2.2
  have e := sarea_add_sarea_add_sarea (P a) (P b) (P c) (P x)
  linarith only [ha, hb, hc, e]

/-- The bottom contact and top contact both see the left point on the positive side of the ray from B. -/
theorem left_above_B_ray {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R)
    (i : Fin 3) : 0 < sarea (ptB b) (P (r i)) (P p) := by
  have e : sarea (ptB b) (P (r i)) (P p) =
      ((P (r i)).1 - b) * (P p).2 + (b - (P p).1) * (P (r i)).2 := by unfold ptB sarea; ring
  have hp := (core_box F S).p_y.1
  have hp' : 0 < (P p).2 := by linarith only [hp]
  have hP : (P p).1 ≤ b := by
    linarith only [left_coordinates F, mul_nonneg F.bottom_pos.le (F.square p).2.2.1]
  rw [e]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (right_horizontal F i)) hp')
    (mul_nonneg (sub_nonneg.mpr hP) (F.square (r i)).2.2.1)

theorem right_above_EB {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (i : Fin 3) : 0 < sarea (ptE l) (ptB b) (P (r i)) := by
  have e : sarea (ptE l) (ptB b) (P (r i)) =
      l * ((P (r i)).1 - b) + b * (P (r i)).2 := by unfold ptE ptB sarea; ring
  rw [e]
  exact add_pos_of_pos_of_nonneg (mul_pos F.left_pos (sub_pos.mpr (right_horizontal F i)))
    (mul_nonneg F.bottom_pos.le (F.square (r i)).2.2.1)

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
