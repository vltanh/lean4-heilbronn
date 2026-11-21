module

public import Heilbronn.Ten.Corners.U3ThreeSide.FixedSigns
public import Heilbronn.Ten.Corners.U3FourSide.Exclusion

/-!
# Exclusion of the three/one split

The nine-point model has the exact factors of the printed rows.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3ThreeSide

open U3 ThreeCorners Cert Cert.Expr

local notation "σ" => ((93 : ℝ) / 1000)

/-- Decide the six primary and three auxiliary signs in manuscript order. -/
def modelSigns (D : Fin 9 → Fin 9 → Fin 9 → ℝ) : Signs :=
  ![decide (0 < D 1 4 6), decide (0 < D 1 4 7), decide (0 < D 1 5 8),
    decide (0 < D 0 6 8), decide (0 < D 2 6 8), decide (0 < D 2 7 8),
    decide (0 < D 3 5 6), decide (0 < D 3 5 7), decide (0 < D 3 4 8)]

private theorem labels_inj {P : Fin 10 → Point} {x y z p q r : Fin 7}
    (F : FanGeometry P x y z) (H : RetainedPair P y p q) (hr : r ∈ lowerC P y) :
    Function.Injective (labels x y z p q r) := by
  have hx : x ∈ upperPoints P := by simp [F.upper]
  have hy : y ∈ upperPoints P := by simp [F.upper]
  have hz : z ∈ upperPoints P := by simp [F.upper]
  have hpq : p ≠ q := by
    rintro rfl
    have h := H.pair_order.gap
    linarith only [h]
  rw [← List.nodup_ofFn]
  simp only [labels, List.ofFn_succ, List.ofFn_zero, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, List.nodup_nil, and_true, Matrix.cons_val_zero, Matrix.cons_val_succ, free_injective.eq_iff, not_or]
  refine ⟨by simp [(free_anchors _).1], by simp [(free_anchors _).2.1],
    by simp [(free_anchors _).2.2], ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨F.yz, F.xy.symm, (upper_lower_ne H.p_side.1 hy).symm,
      (upper_lower_ne H.q_side.1 hy).symm, (upper_lower_ne hr.1 hy).symm⟩
  · exact ⟨F.xz.symm, (upper_lower_ne H.p_side.1 hz).symm,
      (upper_lower_ne H.q_side.1 hz).symm, (upper_lower_ne hr.1 hz).symm⟩
  · exact ⟨(upper_lower_ne H.p_side.1 hx).symm, (upper_lower_ne H.q_side.1 hx).symm,
      (upper_lower_ne hr.1 hx).symm⟩
  · exact ⟨hpq, mixed_ne H.p_side hr⟩
  · exact ⟨mixed_ne H.q_side hr, not_false⟩

private theorem area_nonzero {P : Fin 10 → Point} {x y z p q r : Fin 7}
    (F : FanGeometry P x y z) (H : RetainedPair P y p q) (hr : r ∈ lowerC P y)
    (i j k : Fin 9) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    modelArea P x y z p q r i j k ≠ 0 := by
  have h := labels_inj F H hr
  exact sarea_ne_zero_of_min_pos (lt_of_lt_of_le (by norm_num) F.floor) _ _ _
    (h.ne ij) (h.ne jk) (h.ne ik)

private theorem top_signs {P : Fin 10 → Point} {x y z p q r : Fin 7}
    (F : FanGeometry P x y z) (H : RetainedPair P y p q) :
    let D := modelArea P x y z p q r
    (0 < D 1 4 6 → 0 < D 1 4 7) ∧ (0 < D 2 7 8 → 0 < D 2 6 8) := by
  have hB : 0 < sarea (P 1) (P (freeIndex p)) (P (freeIndex q)) := by
    rw [F.anchorB]; linarith only [H.pair_order.atB]
  have hC : 0 < sarea (P 2) (P (freeIndex p)) (P (freeIndex q)) := by
    rw [F.anchorC]; linarith only [H.pair_order.atC]
  have hz : z ∈ upperPoints P := by simp [F.upper]
  have hz' := upper_inside F.square F.anchorA F.anchorB F.anchorC
    (lt_of_lt_of_le (by norm_num) F.floor) hz
  have hZ := hz'.2.1
  rw [F.anchorB, F.anchorC, show sarea (1, 1) (0, 1) (P (freeIndex z)) = 1 - (P (freeIndex z)).2 by
    unfold sarea; ring] at hZ
  have hPlt : (P (freeIndex p)).2 < 1 := (show (P (freeIndex p)).2 < (P (freeIndex p)).1
    from H.p_side.1).trans_le (F.square (freeIndex p)).2.1
  refine ⟨?_, ?_⟩
  · intro hp
    exact top_ray_chain (show (P 1).2 = 1 by rw [F.anchorB])
      (show (P (freeIndex z)).2 < 1 by linarith only [hZ]) (F.square (freeIndex p)).2.2.2
      (F.square (freeIndex q)).2.2.2 hp hB
  · intro hq
    exact top_ray_chain (show (P 2).2 = 1 by rw [F.anchorC]) hPlt (F.square (freeIndex q)).2.2.2
      (F.square (freeIndex r)).2.2.2 hC hq

private theorem valid_model_signs {P : Fin 10 → Point} {x y z p q r : Fin 7}
    (F : FanGeometry P x y z) (H : RetainedPair P y p q) (hr : r ∈ lowerC P y) :
    ValidSigns (modelSigns (modelArea P x y z p q r)) = true := by
  let D := modelArea P x y z p q r
  let s := modelSigns D
  have nz (i j k : Fin 9) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) : D i j k ≠ 0 :=
    area_nonzero F H hr i j k ij jk ik
  have cmono := top_signs (r := r) F H
  have hsign₀ : (!s 0 || s 1) = true := by
    by_cases g : 0 < D 1 4 6
    · have h : 0 < D 1 4 7 := cmono.1 g
      simp [s, modelSigns, g, h]
    · simp [s, modelSigns, g]
  have hsign₁ : (!s 5 || s 4) = true := by
    by_cases g : 0 < D 2 7 8
    · have h : 0 < D 2 6 8 := cmono.2 g
      simp [s, modelSigns, g, h]
    · simp [s, modelSigns, g]
  have hsign₂ : (s 0 || (s 4 && s 6)) = true := by
    by_cases g : 0 < D 1 4 6
    · simp [s, modelSigns, g]
    · have hn := lt_of_le_of_ne (le_of_not_gt g) (nz 1 4 6 (by decide) (by decide) (by decide))
      have h₆ : 0 < D 3 5 6 := (bz_negative F H.p_side hn).1
      have h₄ : 0 < D 2 6 8 := by
        rcases (nz 2 6 8 (by decide) (by decide) (by decide)).lt_or_gt with h | h
        · exact (g (c_negative F H.p_side hr h).1).elim
        · exact h
      simp [s, modelSigns, g, h₄, h₆]
  have hsign₃ : (s 1 || (s 5 && s 7)) = true := by
    by_cases g : 0 < D 1 4 7
    · simp [s, modelSigns, g]
    · have hn := lt_of_le_of_ne (le_of_not_gt g) (nz 1 4 7 (by decide) (by decide) (by decide))
      have h₇ : 0 < D 3 5 7 := (bz_negative F H.q_side hn).1
      have h₅ : 0 < D 2 7 8 := by
        rcases (nz 2 7 8 (by decide) (by decide) (by decide)).lt_or_gt with h | h
        · exact (g (c_negative F H.q_side hr h).1).elim
        · exact h
      simp [s, modelSigns, g, h₅, h₇]
  have hsign₄ : (!s 2 || (s 3 && s 4 && s 5 && !s 8)) = true := by
    by_cases g : 0 < D 1 5 8
    · obtain ⟨h₃, h₄, h₅, h₈, -, -⟩ := bx_positive F H hr g
      change 0 < D 0 6 8 at h₃
      change 0 < D 2 6 8 at h₄
      change 0 < D 2 7 8 at h₅
      have h₈' : ¬ 0 < D 3 4 8 := not_lt_of_ge h₈.le
      simp [s, modelSigns, g, h₃, h₄, h₅, h₈']
    · simp [s, modelSigns, g]
  have hsign₅ : (s 3 || (!s 2 && s 0 && s 8)) = true := by
    by_cases g : 0 < D 0 6 8
    · simp [s, modelSigns, g]
    · have hn := lt_of_le_of_ne (le_of_not_gt g) (nz 0 6 8 (by decide) (by decide) (by decide))
      obtain ⟨h₂, h₀, h₈, -⟩ := ap_negative F H hr hn
      have h₂' : ¬ 0 < D 1 5 8 := not_lt_of_ge h₂.le
      change 0 < D 1 4 6 at h₀
      change 0 < D 3 4 8 at h₈
      simp [s, modelSigns, g, h₂', h₀, h₈]
  have hsign₆ : (s 4 || (s 0 && !s 2 && !s 6)) = true := by
    by_cases g : 0 < D 2 6 8
    · simp [s, modelSigns, g]
    · have hn := lt_of_le_of_ne (le_of_not_gt g) (nz 2 6 8 (by decide) (by decide) (by decide))
      obtain ⟨h₀, h₂, h₆, -⟩ := c_negative F H.p_side hr hn
      have h₂' : ¬ 0 < D 1 5 8 := not_lt_of_ge h₂.le
      have h₆' : ¬ 0 < D 3 5 6 := not_lt_of_ge h₆.le
      change 0 < D 1 4 6 at h₀
      simp [s, modelSigns, g, h₀, h₂', h₆']
  have hsign₇ : (s 5 || (s 1 && !s 2 && !s 7)) = true := by
    by_cases g : 0 < D 2 7 8
    · simp [s, modelSigns, g]
    · have hn := lt_of_le_of_ne (le_of_not_gt g) (nz 2 7 8 (by decide) (by decide) (by decide))
      obtain ⟨h₁, h₂, h₇, -⟩ := c_negative F H.q_side hr hn
      have h₂' : ¬ 0 < D 1 5 8 := not_lt_of_ge h₂.le
      have h₇' : ¬ 0 < D 3 5 7 := not_lt_of_ge h₇.le
      change 0 < D 1 4 7 at h₁
      simp [s, modelSigns, g, h₁, h₂', h₇']
  change ValidSigns s = true
  simp only [ValidSigns, hsign₀, hsign₁, hsign₂, hsign₃, hsign₄, hsign₅, hsign₆, hsign₇, Bool.and_true]


private theorem chosen_direction {d : ℝ} {dir : Bool} (hnz : d ≠ 0)
    (h : (dir == decide (0 < d)) = true) : strictSign dir d := by
  cases dir
  · change d < 0
    have hn : ¬ 0 < d := by simpa using h
    exact lt_of_le_of_ne (le_of_not_gt hn) hnz
  · simpa [strictSign] using h

private theorem triangle_factor_of_direction {P : Fin 10 → Point} {x y z p q r : Fin 7}
    (F : FanGeometry P x y z) (dir : Bool) (i j k : Fin 9)
    (h : strictSign dir (modelArea P x y z p q r i j k)) :
    0 ≤ (triFactor dir i j k).eval (unitCoordinates (raw (P (freeIndex y)) (P (freeIndex z))
      (P (freeIndex x)) (P (freeIndex p)) (P (freeIndex q)) (P (freeIndex r)))) := by
  rw [eval_triFactor]
  have e (n : Fin 9) : vertices (P (freeIndex y)) (P (freeIndex z)) (P (freeIndex x))
      (P (freeIndex p)) (P (freeIndex q)) (P (freeIndex r)) n = P (labels x y z p q r n) := by
    fin_cases n
    · exact F.anchorA.symm
    · exact F.anchorB.symm
    · exact F.anchorC.symm
    all_goals rfl
  rw [e, e, e]
  cases dir
  · have hn : 0 < sarea (P (labels x y z p q r i)) (P (labels x y z p q r k))
        (P (labels x y z p q r j)) := by
      rw [sarea_swap₂₃]
      exact neg_pos.mpr h
    have hp := positive_clearance F _ _ _ hn
    rw [sarea_swap₂₃] at hp
    exact sub_nonneg.mpr hp
  · exact sub_nonneg.mpr (positive_clearance F _ _ _ h)

private theorem all_triangle_directions {P : Fin 10 → Point} {x y z p q r : Fin 7}
    (F : FanGeometry P x y z) (H : RetainedPair P y p q) (hr : r ∈ lowerC P y)
    (dir : Bool) (i j k : Fin 9)
    (h : available (modelSigns (modelArea P x y z p q r)) (.triangle dir i j k) = true) :
    strictSign dir (modelArea P x y z p q r i j k) := by
  by_cases hh : .triangle dir i j k ∈ fixedSigns
  · exact fixed_model_sign F H hr hh
  have hn : fixedSigns.contains (.triangle dir i j k) = false := by simp [hh]
  simp only [available, hn, Bool.false_or] at h
  split at h
  all_goals try contradiction
  all_goals rename_i heq
  all_goals cases heq
  all_goals try solve
    | exact chosen_direction (area_nonzero F H hr _ _ _ (by decide) (by decide) (by decide)) h
  · have h' : ¬ 0 < modelArea P x y z p q r 1 4 6 := by simpa [modelSigns] using h
    have hneg := lt_of_le_of_ne (le_of_not_gt h') (area_nonzero F H hr 1 4 6 (by decide) (by decide) (by decide))
    exact zpq_of_bz_negative F H hneg
  · have h' : 0 < modelArea P x y z p q r 1 5 8 := by simpa [modelSigns] using h
    exact (bx_positive F H hr h').2.2.2.2.1

private theorem all_conditional_factors {P : Fin 10 → Point} {x y z p q r : Fin 7}
    (F : FanGeometry P x y z) (H : RetainedPair P y p q) (hr : r ∈ lowerC P y)
    (kind : Conditional)
    (h : available (modelSigns (modelArea P x y z p q r)) (.conditional kind) = true) :
    0 ≤ (conditionalFactor kind).eval (unitCoordinates (raw (P (freeIndex y)) (P (freeIndex z))
      (P (freeIndex x)) (P (freeIndex p)) (P (freeIndex q)) (P (freeIndex r)))) := by
  let D := modelArea P x y z p q r
  let s := modelSigns D
  have hn : fixedSigns.contains (.conditional kind) = false := by cases kind <;> decide +kernel
  change available s (.conditional kind) = true at h
  simp only [available, hn, Bool.false_or] at h
  have neg {i j k : Fin 9} (h₁ : ¬ 0 < D i j k) (ij : i ≠ j := by decide)
      (jk : j ≠ k := by decide) (ik : i ≠ k := by decide) : D i j k < 0 :=
    lt_of_le_of_ne (le_of_not_gt h₁) (area_nonzero F H hr i j k ij jk ik)
  cases kind
  · have hp : 0 < D 1 4 6 := by simpa [s, modelSigns] using h
    have hl := p_wide F H.p_side hp
    norm_num [conditionalFactor, threshold, raw]
    linarith only [hl]
  · have hp : 0 < D 1 4 7 := by simpa [s, modelSigns] using h
    have hl := q_wide F H hp
    norm_num [conditionalFactor, threshold, raw]
    linarith only [hl]
  · have hh : (¬ 0 < D 1 4 6) ∨ (¬ 0 < D 2 6 8) := by simpa [s, modelSigns] using h
    have hl : (P (freeIndex p)).2 ≤ 177 / 1000 := by
      rcases hh with hh | hh
      · exact (bz_negative F H.p_side (neg hh)).2.2
      · exact (c_negative F H.p_side hr (neg hh)).2.2.2
    norm_num [conditionalFactor, threshold, raw]
    linarith only [hl]
  · have hh : (¬ 0 < D 1 4 7) ∨ (¬ 0 < D 2 7 8) := by simpa [s, modelSigns] using h
    have hl : (P (freeIndex q)).2 ≤ 177 / 1000 := by
      rcases hh with hh | hh
      · exact (bz_negative F H.q_side (neg hh)).2.2
      · exact (c_negative F H.q_side hr (neg hh)).2.2.2
    norm_num [conditionalFactor, threshold, raw]
    linarith only [hl]
  · have hh : (0 < D 1 5 8) ∨ (¬ 0 < D 0 6 8) := by simpa [s, modelSigns] using h
    have hl : (823 / 1000 : ℝ) ≤ (P (freeIndex r)).1 := by
      rcases hh with hh | hh
      · exact (bx_positive F H hr hh).2.2.2.2.2
      · exact (ap_negative F H hr (neg hh)).2.2.2
    norm_num [conditionalFactor, threshold, raw]
    linarith only [hl]
  · have hh : ¬ 0 < D 1 5 8 := by simpa [s, modelSigns] using h
    have hl := r_low F hr (neg hh)
    norm_num [conditionalFactor, threshold, raw]
    linarith only [hl]

/-- The distributed upper family with three A-side lower points and one
C-side lower point has minimum area below the exclusion threshold. -/
theorem excludes_three_one : U3FourSide.ExcludesSplit 3 1 := by
  intro P x y z F ha hc
  obtain ⟨r, hr⟩ := Set.ncard_eq_one.mp hc
  have hr' : r ∈ lowerC P y := by rw [hr]; simp
  obtain ⟨p, q, H⟩ := exists_retained_pair F ha
  let w := unitCoordinates (raw (P (freeIndex y)) (P (freeIndex z)) (P (freeIndex x))
    (P (freeIndex p)) (P (freeIndex q)) (P (freeIndex r)))
  let s := modelSigns (modelArea P x y z p q r)
  have hoff := (y_offset F ha).le
  obtain ⟨hbox, hAff, hQuad⟩ := scalar_factors F H hr' hoff
  apply contradiction_of_signs w s hbox (valid_model_signs F H hr')
  intro a hu
  cases a with
  | affine i => exact hAff i
  | quadratic i => exact hQuad i
  | conditional kind => exact all_conditional_factors F H hr' kind hu
  | triangle dir i j k => exact
      triangle_factor_of_direction F dir i j k (all_triangle_directions F H hr' dir i j k hu)

end Heilbronn.Ten.Corners.U3ThreeSide
