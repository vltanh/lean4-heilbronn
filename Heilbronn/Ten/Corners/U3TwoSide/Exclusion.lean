module

public import Heilbronn.Ten.Corners.U3TwoSide.FixedSigns
public import Heilbronn.Ten.Corners.U3FourSide.Exclusion

/-!
# Exclusion of the two/two upper fan split
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3TwoSide

open U3 ThreeCorners Cert Cert.Expr
open U3ThreeSide (labels modelArea strictSign free_anchors free_injective upper_lower_ne
  mixed_ne positive_clearance)

/-- Decide the four primary signs and the extra CPS sign. -/
def modelSigns (D : Fin 9 → Fin 9 → Fin 9 → ℝ) : Signs :=
  ![decide (0 < D 1 4 6), decide (0 < D 1 5 8), decide (0 < D 3 5 6),
    decide (0 < D 3 4 8), decide (0 < D 2 6 8)]

private theorem labels_inj {P : Fin 10 → Point} {x y z p r s : Fin 7}
    (F : FanGeometry P x y z) (H : CSupport P x y r s) (hP : ASelection P y p r) :
    Function.Injective (labels x y z p r s) := by
  have hx : x ∈ upperPoints P := by simp [F.upper]
  have hy : y ∈ upperPoints P := by simp [F.upper]
  have hz : z ∈ upperPoints P := by simp [F.upper]
  rw [← List.nodup_ofFn]
  simp only [labels, List.ofFn_succ, List.ofFn_zero, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, List.nodup_nil, and_true, Matrix.cons_val_zero, Matrix.cons_val_succ, free_injective.eq_iff, not_or]
  refine ⟨by simp [(free_anchors _).1], by simp [(free_anchors _).2.1],
    by simp [(free_anchors _).2.2], ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨F.yz, F.xy.symm, (upper_lower_ne hP.side.1 hy).symm,
      (upper_lower_ne H.r_side.1 hy).symm, (upper_lower_ne H.s_side.1 hy).symm⟩
  · exact ⟨F.xz.symm, (upper_lower_ne hP.side.1 hz).symm,
      (upper_lower_ne H.r_side.1 hz).symm, (upper_lower_ne H.s_side.1 hz).symm⟩
  · exact ⟨(upper_lower_ne hP.side.1 hx).symm, (upper_lower_ne H.r_side.1 hx).symm,
      (upper_lower_ne H.s_side.1 hx).symm⟩
  · exact ⟨mixed_ne hP.side H.r_side, mixed_ne hP.side H.s_side⟩
  · exact ⟨H.distinct, not_false⟩

private theorem area_nonzero {P : Fin 10 → Point} {x y z p r s : Fin 7}
    (F : FanGeometry P x y z) (H : CSupport P x y r s) (hP : ASelection P y p r)
    (i j k : Fin 9) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    modelArea P x y z p r s i j k ≠ 0 := by
  have h := labels_inj F H hP
  exact sarea_ne_zero_of_min_pos (lt_of_lt_of_le (by norm_num) F.floor) _ _ _
    (h.ne ij) (h.ne jk) (h.ne ik)

private theorem valid_model_signs {P : Fin 10 → Point} {x y z p r s : Fin 7}
    (F : FanGeometry P x y z) (H : CSupport P x y r s) (hP : ASelection P y p r) :
    ValidSigns (modelSigns (modelArea P x y z p r s)) = true := by
  let D := modelArea P x y z p r s
  change ValidSigns (modelSigns D) = true
  by_cases h : 0 < D 1 4 6
  · simp [ValidSigns, modelSigns, h]
  · have hn := lt_of_le_of_ne (le_of_not_gt h)
      (area_nonzero F H hP 1 4 6 (by decide) (by decide) (by decide))
    have hp : 0 < D 2 6 8 := cps_of_bzp_negative F H hP hn
    simp [ValidSigns, modelSigns, h, hp]
private theorem chosen_direction {d : ℝ} {dir : Bool} (hnz : d ≠ 0)
    (h : (dir == decide (0 < d)) = true) : strictSign dir d := by
  cases dir
  · change d < 0
    have hn : ¬ 0 < d := by simpa using h
    exact lt_of_le_of_ne (le_of_not_gt hn) hnz
  · simpa [strictSign] using h

private theorem triangle_factor_of_direction {P : Fin 10 → Point} {x y z p r s : Fin 7}
    (F : FanGeometry P x y z) (dir : Bool) (i j k : Fin 9)
    (h : strictSign dir (modelArea P x y z p r s i j k)) :
    0 ≤ (triFactor dir i j k).eval (unitCoordinates (raw (P (freeIndex y)) (P (freeIndex z))
      (P (freeIndex x)) (P (freeIndex p)) (P (freeIndex r)) (P (freeIndex s)))) := by
  rw [eval_triFactor]
  have e (n : Fin 9) : vertices (P (freeIndex y)) (P (freeIndex z)) (P (freeIndex x))
      (P (freeIndex p)) (P (freeIndex r)) (P (freeIndex s)) n = P (labels x y z p r s n) := by
    fin_cases n
    · exact F.anchorA.symm
    · exact F.anchorB.symm
    · exact F.anchorC.symm
    all_goals rfl
  rw [e, e, e]
  cases dir
  · have hn : 0 < sarea (P (labels x y z p r s i)) (P (labels x y z p r s k))
        (P (labels x y z p r s j)) := by
      rw [sarea_swap₂₃]
      exact neg_pos.mpr h
    have hp := positive_clearance F _ _ _ hn
    rw [sarea_swap₂₃] at hp
    exact sub_nonneg.mpr hp
  · exact sub_nonneg.mpr (positive_clearance F _ _ _ h)

private theorem all_triangle_directions {P : Fin 10 → Point} {x y z p r s : Fin 7}
    (F : FanGeometry P x y z) (H : CSupport P x y r s) (hP : ASelection P y p r)
    (dir : Bool) (i j k : Fin 9)
    (h : available (modelSigns (modelArea P x y z p r s)) (.triangle dir i j k) = true) :
    strictSign dir (modelArea P x y z p r s i j k) := by
  by_cases hh : .triangle dir i j k ∈ fixedSigns
  · exact fixed_model_sign F H hP hh
  have hn : fixedSigns.contains (.triangle dir i j k) = false := by simp [hh]
  simp only [available, hn, Bool.false_or] at h
  split at h
  all_goals try contradiction
  all_goals rename_i heq
  all_goals cases heq
  all_goals try solve
    | exact chosen_direction (area_nonzero F H hP _ _ _ (by decide) (by decide) (by decide)) h
  · have h' : 0 < modelArea P x y z p r s 1 5 8 := by simpa [modelSigns] using h
    exact (bxs_positive F H hP h').2
  · have h' : ¬ 0 < modelArea P x y z p r s 1 5 8 := by simpa [modelSigns] using h
    have hn := lt_of_le_of_ne (le_of_not_gt h')
      (area_nonzero F H hP 1 5 8 (by decide) (by decide) (by decide))
    exact yxs_of_bxs_negative F H hn

private theorem all_conditional_factors {P : Fin 10 → Point} {x y z p r s : Fin 7}
    (F : FanGeometry P x y z) (H : CSupport P x y r s) (hP : ASelection P y p r)
    (kind : Conditional)
    (h : available (modelSigns (modelArea P x y z p r s)) (.conditional kind) = true) :
    0 ≤ (conditionalFactor kind).eval (unitCoordinates (raw (P (freeIndex y)) (P (freeIndex z))
      (P (freeIndex x)) (P (freeIndex p)) (P (freeIndex r)) (P (freeIndex s)))) := by
  cases kind
  have hn : fixedSigns.contains (.conditional .sWide) = false := by decide +kernel
  simp only [available, hn, Bool.false_or] at h
  have hs : 0 < modelArea P x y z p r s 1 5 8 := by simpa [modelSigns] using h
  have hw := (bxs_positive F H hP hs).1
  norm_num [conditionalFactor, raw]
  linarith only [hw]

private theorem excludes_aligned {P : Fin 10 → Point} {x y z : Fin 7}
    (F : FanGeometry P x y z) (ha : (lowerA P y).ncard = 2) (hc : (lowerC P y).ncard = 2)
    (hoff : 1 - (P (freeIndex y)).2 ≤ (P (freeIndex y)).1) : False := by
  obtain ⟨r, s, H⟩ := exists_c_support F hoff hc
  obtain ⟨p, hP⟩ := exists_selected F H ha
  let w := unitCoordinates (raw (P (freeIndex y)) (P (freeIndex z)) (P (freeIndex x))
    (P (freeIndex p)) (P (freeIndex r)) (P (freeIndex s)))
  let signs := modelSigns (modelArea P x y z p r s)
  obtain ⟨hbox, hAff, hQuad⟩ := scalar_factors F H hP hoff
  apply contradiction_of_signs w signs hbox (valid_model_signs F H hP)
  intro a hu
  cases a with
  | affine i => exact hAff i
  | quadratic i => exact hQuad i
  | conditional kind => exact all_conditional_factors F H hP kind hu
  | triangle dir i j k =>
    exact triangle_factor_of_direction F dir i j k (all_triangle_directions F H hP dir i j k hu)

/-- Two lower vertices on each side of the middle upper ray are impossible. -/
theorem excludes_two_two : U3FourSide.ExcludesSplit 2 2 := by
  intro P x y z F ha hc
  by_cases h : 1 - (P (freeIndex y)).2 ≤ (P (freeIndex y)).1
  · exact excludes_aligned F ha hc h
  · obtain ⟨Q, F', hA, hC, hf⟩ := mirror_fan F
    have h' : 1 - (Q (freeIndex y)).2 ≤ (Q (freeIndex y)).1 := by
      rw [hf y]
      have h := le_of_lt (lt_of_not_ge h)
      change 1 - (1 - (P (freeIndex y)).1) ≤ 1 - (P (freeIndex y)).2
      linarith only [h]
    exact excludes_aligned F' (hA ▸ hc) (hC ▸ ha) h'

end Heilbronn.Ten.Corners.U3TwoSide
