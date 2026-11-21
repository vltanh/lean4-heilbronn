module

public import Heilbronn.Ten.Corners.U3TwoSide.Evaluation

/-!
# Conditional orientation facts for the two/two rows
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3TwoSide

open U3 ThreeCorners U3ThreeSide

/-- If BZP is negative, the C ray of S cannot enter BCP. -/
theorem cps_of_bzp_negative {P : Fin 10 → Point} {x y z p r s : Fin 7}
    (F : FanGeometry P x y z) (H : CSupport P x y r s) (hP : ASelection P y p r)
    (hb : sarea (P 1) (P (freeIndex z)) (P (freeIndex p)) < 0) :
    0 < sarea (P 2) (P (freeIndex p)) (P (freeIndex s)) := by
  rcases (c_ray_ne F (mixed_ne hP.side H.s_side)).lt_or_gt with hc | hc
  · exact (lt_asymm hb (c_negative F hP.side H.s_side hc).1).elim
  · exact hc

/-- A positive BXS sign places X, Y, Z in ABS, forcing the wide S
factor and the positive APS sign. -/
theorem bxs_positive {P : Fin 10 → Point} {x y z p r s : Fin 7}
    (F : FanGeometry P x y z) (H : CSupport P x y r s) (hP : ASelection P y p r)
    (hb : 0 < sarea (P 1) (P (freeIndex x)) (P (freeIndex s))) :
    (823 / 1000 : ℝ) ≤ (P (freeIndex s)).1 ∧
      0 < sarea (P 0) (P (freeIndex p)) (P (freeIndex s)) := by
  obtain ⟨hy, hz⟩ := inside_of_C_side F H.s_side
  have hx := upper_inside_ABL_of_positive F (by simp [F.upper]) H.s_side.1 hb
  have xx : x ∈ upperPoints P := by simp [F.upper]
  have xy : y ∈ upperPoints P := by simp [F.upper]
  have xz : z ∈ upperPoints P := by simp [F.upper]
  have h₁ : (823 / 1000 : ℝ) ≤ (P (freeIndex s)).1 := by
    let f : Fin 6 → Fin 10 := ![1, 0, freeIndex s, freeIndex x, freeIndex y, freeIndex z]
    have hf : Function.Injective f := by
      rw [← List.nodup_ofFn]
      simp [f, List.ofFn_succ, free_injective.eq_iff, (free_anchors _).1, (free_anchors _).2.1,
        (upper_lower_ne H.s_side.1 xx), (upper_lower_ne H.s_side.1 xy), (upper_lower_ne H.s_side.1 xz),
        F.xy, F.xz, F.yz]
    have h := three_actual_inside_floor F f hf (fun i => by fin_cases i; exacts [hx, hy, hz])
    change (823 / 1000 : ℝ) ≤ sarea (P 1) (P 0) (P (freeIndex s)) at h
    rw [F.anchorA, F.anchorB, show sarea (0, 1) (0, 0) (P (freeIndex s)) = (P (freeIndex s)).1 by
      unfold sarea; ring] at h
    exact h
  refine ⟨h₁, ?_⟩
  have hn := sarea_ne_zero_of_min_pos (lt_of_lt_of_le (by norm_num) F.floor) 0
    (freeIndex p) (freeIndex s) (free_anchors p).1 (free_injective.ne (mixed_ne hP.side H.s_side))
    (free_anchors s).1
  rcases hn.lt_or_gt with ha | ha
  · have hp := lower_inside_ABR_of_negative F hP.side H.s_side ha
    let g : Fin 4 → Fin 10 := ![freeIndex x, freeIndex y, freeIndex z, freeIndex p]
    have hg : Function.Injective g := by
      rw [← List.nodup_ofFn]
      simp [g, List.ofFn_succ, free_injective.eq_iff,
        (upper_lower_ne hP.side.1 xx).symm, (upper_lower_ne hP.side.1 xy).symm,
        (upper_lower_ne hP.side.1 xz).symm, F.xy, F.xz, F.yz]
    exact (no_four_actual_inside F g hg (fun i => by fin_cases i; exacts [hx, hy, hz, hp])).elim
  · exact ha

/-- The XS line is negative at Y when it is negative at B. The affine
determinant identity for B,C,R expresses the absence of alternating signs. -/
theorem yxs_of_bxs_negative {P : Fin 10 → Point} {x y z r s : Fin 7}
    (F : FanGeometry P x y z) (H : CSupport P x y r s)
    (hb : sarea (P 1) (P (freeIndex x)) (P (freeIndex s)) < 0) :
    sarea (P (freeIndex y)) (P (freeIndex x)) (P (freeIndex s)) < 0 := by
  let B := P 1
  let C := P 2
  let R := P (freeIndex r)
  let S := P (freeIndex s)
  let X := P (freeIndex x)
  let Y := P (freeIndex y)
  have hy : y ∈ upperPoints P := by simp [F.upper]
  have hx : x ∈ upperPoints P := by simp [F.upper]
  have hBCY : sarea B C Y < 0 := by
    rw [sarea_swap₁₂ C B Y]
    exact neg_neg_of_pos F.outerY.2.1
  have hBCR : sarea B C R < 0 := by
    rw [sarea_swap₁₂ C B R]
    exact neg_neg_of_pos (Heilbronn.inTri_pos H.s_inside)
  have hCRY : sarea C R Y < 0 := by
    rw [sarea_swap₁₂ R C Y, show C = (1, 1) from F.anchorC]
    exact neg_neg_of_pos (upper_right_vertex hy H.r_side.1
      ((show Y.1 < Y.2 from hy).trans_le (F.square (freeIndex y)).2.2.2)
      (F.square (freeIndex r)).2.1)
  have hRBY : 0 < sarea R B Y := by
    rw [sarea_cycle Y R B, sarea_cycle B Y R]
    exact H.r_side.2
  have hXSR : sarea X S R < 0 := by
    rw [sarea_swap₂₃ X R S]
    exact neg_neg_of_pos H.s_x.2.1
  have hXSB : sarea X S B < 0 := by rw [sarea_cycle B X S]; exact hb
  have hXSC : 0 < sarea X S C := by
    rw [sarea_cycle C X S, sarea_cycle S C X, show C = (1, 1) from F.anchorC]
    exact upper_right_vertex hx H.s_side.1
      ((show X.1 < X.2 from hx).trans_le (F.square (freeIndex x)).2.2.2)
      (F.square (freeIndex s)).2.1
  have e := line_affine_identity B C R Y X S
  change sarea Y X S < 0
  rw [← sarea_cycle Y X S]
  by_contra! hn
  linarith only [e, mul_nonpos_of_nonpos_of_nonneg hBCR.le hn,
    mul_pos_of_neg_of_neg hBCY hXSR, mul_pos_of_neg_of_neg hCRY hXSB, mul_pos hRBY hXSC]

end Heilbronn.Ten.Corners.U3TwoSide
