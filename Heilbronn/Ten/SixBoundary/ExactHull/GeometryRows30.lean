module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData07
public import Heilbronn.Ten.SixBoundary.ExactHull.Tables30

/-! Geometric verification of the exact-hull leaf factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert.Expr Cover SignTrace
open TwoLowerSide (physical vertices triangleTests_sound)
open TwoLowerTop (three_quad_cost)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

section

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem geometryN0435 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0435) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0435_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0435, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 4 1 6 9 (by decide) ⟨(sign_at_index hs 11 (0,4,6) true (by decide +kernel)), (sign_at_index hs 37 (4,1,6) true (by decide +kernel)), (sign_at_index hs 77 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 10 (0,4,9) true (by decide +kernel)), (sign_at_index hs 28 (4,1,9) true (by decide +kernel)), (sign_at_index hs 95 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 7 1 6 (by decide) ⟨(sign_at_index hs 46 (0,7,6) true (by decide +kernel)), (sign_at_index hs 49 (7,1,6) true (by decide +kernel)), (sign_at_index hs 77 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 7)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 8 6 7 (by decide) ⟨(sign_at_index hs 4 (2,8,7) true (by decide +kernel)), (sign_at_index hs 27 (8,6,7) true (by decide +kernel)), (sign_at_index hs 47 (6,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 6) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 6 7 8 (by decide) ⟨(sign_at_index hs 80 (3,4,7) true (by decide +kernel)), (sign_at_index hs 50 (4,6,7) true (by decide +kernel)), (sign_at_index hs 48 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 86 (3,4,8) true (by decide +kernel)), (sign_at_index hs 21 (4,6,8) true (by decide +kernel)), (sign_at_index hs 105 (6,3,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 9 8 (by decide) ⟨(sign_at_index hs 86 (3,4,8) true (by decide +kernel)), (sign_at_index hs 32 (4,9,8) true (by decide +kernel)), (sign_at_index hs 31 (9,3,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 4 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 1 6 9 (by decide) ⟨(sign_at_index hs 28 (4,1,9) true (by decide +kernel)), (sign_at_index hs 106 (1,6,9) true (by decide +kernel)), (sign_at_index hs 16 (6,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 4 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 1 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 10 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 13 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 16 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 17 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 18 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 19 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 20 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 21 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 22 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 23 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 24 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 25 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 26 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 27 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 3 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 4 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 8 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 9 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hmix.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 7 1 6 (by decide) ⟨(sign_at_index hs 72 (0,2,6) true (by decide +kernel)), (sign_at_index hs 47 (2,7,6) true (by decide +kernel)), (sign_at_index hs 49 (7,1,6) true (by decide +kernel)), (sign_at_index hs 77 (1,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 7 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 7 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 8 6 7 (by decide) ⟨(sign_at_index hs 78 (0,2,7) true (by decide +kernel)), (sign_at_index hs 4 (2,8,7) true (by decide +kernel)), (sign_at_index hs 27 (8,6,7) true (by decide +kernel)), (sign_at_index hs 46 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 8 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 9 6 7 (by decide) ⟨(sign_at_index hs 78 (0,2,7) true (by decide +kernel)), (sign_at_index hs 7 (2,9,7) true (by decide +kernel)), (sign_at_index hs 26 (9,6,7) true (by decide +kernel)), (sign_at_index hs 46 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 9 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 4 5 1 6 9 (by decide) ⟨(sign_at_index hs 59 (0,4,5) true (by decide +kernel)), (sign_at_index hs 71 (4,5,1) true (by decide +kernel)), (sign_at_index hs 61 (5,1,0) true (by decide +kernel)), (sign_at_index hs 60 (1,0,4) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 11 (0,4,6) true (by decide +kernel)), (sign_at_index hs 75 (4,5,6) true (by decide +kernel)), (sign_at_index hs 76 (5,1,6) true (by decide +kernel)), (sign_at_index hs 77 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 10 (0,4,9) true (by decide +kernel)), (sign_at_index hs 93 (4,5,9) true (by decide +kernel)), (sign_at_index hs 94 (5,1,9) true (by decide +kernel)), (sign_at_index hs 95 (1,0,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 4 5 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := three_quad_cost p 3 4 5 6 7 8 9 (by decide)
        ⟨(sign_at_index hs 68 (3,4,5) true (by decide +kernel)), (sign_at_index hs 75 (4,5,6) true (by decide +kernel)), (sign_at_index hs 41 (5,6,3) true (by decide +kernel)), (sign_at_index hs 74 (6,3,4) true (by decide +kernel))⟩ ⟨(sign_at_index hs 80 (3,4,7) true (by decide +kernel)), (sign_at_index hs 81 (4,5,7) true (by decide +kernel)), (sign_at_index hs 51 (5,6,7) true (by decide +kernel)), (sign_at_index hs 48 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 86 (3,4,8) true (by decide +kernel)), (sign_at_index hs 87 (4,5,8) true (by decide +kernel)), (sign_at_index hs 22 (5,6,8) true (by decide +kernel)), (sign_at_index hs 105 (6,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 92 (3,4,9) true (by decide +kernel)), (sign_at_index hs 93 (4,5,9) true (by decide +kernel)), (sign_at_index hs 17 (5,6,9) true (by decide +kernel)), (sign_at_index hs 107 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 4 5 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 5 6 (by decide) (by decide) (by decide)]
      norm_num [s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 6 7 9 (by decide) ⟨(sign_at_index hs 93 (4,5,9) true (by decide +kernel)), (sign_at_index hs 17 (5,6,9) true (by decide +kernel)), (sign_at_index hs 26 (6,7,9) true (by decide +kernel)), (sign_at_index hs 8 (7,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 4 5 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 4 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 6 8 9 (by decide) ⟨(sign_at_index hs 93 (4,5,9) true (by decide +kernel)), (sign_at_index hs 17 (5,6,9) true (by decide +kernel)), (sign_at_index hs 25 (6,8,9) true (by decide +kernel)), (sign_at_index hs 32 (8,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 4 5 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 4 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 1 6 7 9 (by decide) ⟨(sign_at_index hs 28 (4,1,9) true (by decide +kernel)), (sign_at_index hs 106 (1,6,9) true (by decide +kernel)), (sign_at_index hs 26 (6,7,9) true (by decide +kernel)), (sign_at_index hs 8 (7,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 4 1 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 4 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 1 6 8 9 (by decide) ⟨(sign_at_index hs 28 (4,1,9) true (by decide +kernel)), (sign_at_index hs 106 (1,6,9) true (by decide +kernel)), (sign_at_index hs 25 (6,8,9) true (by decide +kernel)), (sign_at_index hs 32 (8,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 4 1 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 4 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 6 7 8 9 (by decide) ⟨(sign_at_index hs 17 (5,6,9) true (by decide +kernel)), (sign_at_index hs 26 (6,7,9) true (by decide +kernel)), (sign_at_index hs 23 (7,8,9) true (by decide +kernel)), (sign_at_index hs 33 (8,5,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 5 6 7 (by decide) (by decide) (by decide), eval_det_at .weakMixed 5 7 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_first 0 2 9 1 6 7 (by decide)
        ⟨(sign_at_index hs 90 (0,2,9) true (by decide +kernel)), (sign_at_index hs 38 (2,9,1) true (by decide +kernel)), (sign_at_index hs 95 (9,1,0) true (by decide +kernel)), (sign_at_index hs 55 (1,0,2) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 72 (0,2,6) true (by decide +kernel)), (sign_at_index hs 15 (2,9,6) true (by decide +kernel)), (sign_at_index hs 106 (9,1,6) true (by decide +kernel)), (sign_at_index hs 77 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 78 (0,2,7) true (by decide +kernel)), (sign_at_index hs 7 (2,9,7) true (by decide +kernel)), (sign_at_index hs 110 (9,1,7) true (by decide +kernel)), (sign_at_index hs 83 (1,0,7) true (by decide +kernel))⟩
        (mul_neg_of_neg_of_pos (sign_at_index hs 14 (9,0,6) false (by decide +kernel)) (sign_at_index hs 6 (9,0,7) true (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 102 (2,1,6) true (by decide +kernel)) (sign_at_index hs 103 (2,1,7) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 0) (V 6) (V 7) - sarea (V 9) (V 6) (V 7))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true, Bool.false_eq_true, ite_false]
      rw [eval_det_at .weakMixed 0 2 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 9 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 6 7 (by decide) (by decide) (by decide), eval_det_at .weakMixed 9 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 0 2 9 1 6 7 (by decide)
        ⟨(sign_at_index hs 90 (0,2,9) true (by decide +kernel)), (sign_at_index hs 38 (2,9,1) true (by decide +kernel)), (sign_at_index hs 95 (9,1,0) true (by decide +kernel)), (sign_at_index hs 55 (1,0,2) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 72 (0,2,6) true (by decide +kernel)), (sign_at_index hs 15 (2,9,6) true (by decide +kernel)), (sign_at_index hs 106 (9,1,6) true (by decide +kernel)), (sign_at_index hs 77 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 78 (0,2,7) true (by decide +kernel)), (sign_at_index hs 7 (2,9,7) true (by decide +kernel)), (sign_at_index hs 110 (9,1,7) true (by decide +kernel)), (sign_at_index hs 83 (1,0,7) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 102 (2,1,6) true (by decide +kernel)) (sign_at_index hs 103 (2,1,7) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 14 (0,9,6) true (by decide +kernel)) (sign_at_index hs 6 (0,9,7) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 2) (V 6) (V 7) - sarea (V 1) (V 6) (V 7))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .weakMixed 0 2 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 9 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 6 7 (by decide) (by decide) (by decide), eval_det_at .weakMixed 1 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_first 3 4 1 6 7 9 (by decide)
        ⟨(sign_at_index hs 69 (3,4,1) true (by decide +kernel)), (sign_at_index hs 37 (4,1,6) true (by decide +kernel)), (sign_at_index hs 96 (1,6,3) true (by decide +kernel)), (sign_at_index hs 74 (6,3,4) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 80 (3,4,7) true (by decide +kernel)), (sign_at_index hs 36 (4,1,7) true (by decide +kernel)), (sign_at_index hs 49 (1,6,7) true (by decide +kernel)), (sign_at_index hs 48 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 92 (3,4,9) true (by decide +kernel)), (sign_at_index hs 28 (4,1,9) true (by decide +kernel)), (sign_at_index hs 106 (1,6,9) true (by decide +kernel)), (sign_at_index hs 107 (6,3,9) true (by decide +kernel))⟩
        (mul_neg_of_neg_of_pos (sign_at_index hs 97 (1,3,7) false (by decide +kernel)) (sign_at_index hs 99 (1,3,9) true (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 50 (4,6,7) true (by decide +kernel)) (sign_at_index hs 16 (4,6,9) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 3) (V 7) (V 9) - sarea (V 1) (V 7) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true, Bool.false_eq_true, ite_false]
      rw [eval_det_at .weakMixed 3 4 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 1 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 7 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 1 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_first 3 8 1 6 7 9 (by decide)
        ⟨(sign_at_index hs 98 (3,8,1) true (by decide +kernel)), (sign_at_index hs 104 (8,1,6) true (by decide +kernel)), (sign_at_index hs 96 (1,6,3) true (by decide +kernel)), (sign_at_index hs 105 (6,3,8) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 109 (3,8,7) true (by decide +kernel)), (sign_at_index hs 108 (8,1,7) true (by decide +kernel)), (sign_at_index hs 49 (1,6,7) true (by decide +kernel)), (sign_at_index hs 48 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 31 (3,8,9) true (by decide +kernel)), (sign_at_index hs 30 (8,1,9) true (by decide +kernel)), (sign_at_index hs 106 (1,6,9) true (by decide +kernel)), (sign_at_index hs 107 (6,3,9) true (by decide +kernel))⟩
        (mul_neg_of_neg_of_pos (sign_at_index hs 97 (1,3,7) false (by decide +kernel)) (sign_at_index hs 99 (1,3,9) true (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 27 (8,6,7) true (by decide +kernel)) (sign_at_index hs 25 (8,6,9) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 3) (V 7) (V 9) - sarea (V 1) (V 7) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true, Bool.false_eq_true, ite_false]
      rw [eval_det_at .weakMixed 3 8 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 1 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 7 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 1 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 52 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 4 6 (by decide) (by decide) (by decide) true (sign_at_index hs 11 (0,4,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 10 (0,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 77 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 46 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 14 (0,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 6 (0,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 18 (0,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 79 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 103 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 47 (2,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (2,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 7 (2,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 86 (3,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 97 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 48 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 31 (3,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 71 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 93 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 1 9 (by decide) (by decide) (by decide) true (sign_at_index hs 28 (4,1,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 50 (4,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 21 (4,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 16 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 8 (4,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 32 (4,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 1 9 (by decide) (by decide) (by decide) true (sign_at_index hs 94 (5,1,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 51 (5,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 9 (5,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 33 (5,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 49 (1,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 106 (1,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 30 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 6 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 27 (6,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 6 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 26 (6,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 7 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 23 (7,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0436 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0436) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  apply N0436_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0436, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 5 6 7 9 (by decide) ⟨(sign_at_index hs 1 (2,5,7) true (by decide +kernel)), (sign_at_index hs 50 (5,6,7) true (by decide +kernel)), (sign_at_index hs 46 (6,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (2,5,9) true (by decide +kernel)), (sign_at_index hs 16 (5,6,9) true (by decide +kernel)), (sign_at_index hs 14 (6,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 6 9 (by decide) ⟨(sign_at_index hs 92 (4,5,9) true (by decide +kernel)), (sign_at_index hs 16 (5,6,9) true (by decide +kernel)), (sign_at_index hs 15 (6,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 4 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 3 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 9 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := three_quad_cost p 3 4 5 6 7 8 9 (by decide)
        ⟨(sign_at_index hs 67 (3,4,5) true (by decide +kernel)), (sign_at_index hs 74 (4,5,6) true (by decide +kernel)), (sign_at_index hs 40 (5,6,3) true (by decide +kernel)), (sign_at_index hs 73 (6,3,4) true (by decide +kernel))⟩ ⟨(sign_at_index hs 79 (3,4,7) true (by decide +kernel)), (sign_at_index hs 80 (4,5,7) true (by decide +kernel)), (sign_at_index hs 50 (5,6,7) true (by decide +kernel)), (sign_at_index hs 47 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 85 (3,4,8) true (by decide +kernel)), (sign_at_index hs 86 (4,5,8) true (by decide +kernel)), (sign_at_index hs 21 (5,6,8) true (by decide +kernel)), (sign_at_index hs 104 (6,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 91 (3,4,9) true (by decide +kernel)), (sign_at_index hs 92 (4,5,9) true (by decide +kernel)), (sign_at_index hs 16 (5,6,9) true (by decide +kernel)), (sign_at_index hs 106 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 4 5 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 5 6 (by decide) (by decide) (by decide)]
      norm_num [s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0439 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0439) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0439_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0439, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 4 1 6 9 (by decide) ⟨(sign_at_index hs 3 (0,4,6) true (by decide +kernel)), (sign_at_index hs 32 (4,1,6) true (by decide +kernel)), (sign_at_index hs 72 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 1 (0,4,9) true (by decide +kernel)), (sign_at_index hs 23 (4,1,9) true (by decide +kernel)), (sign_at_index hs 90 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 5 1 6 9 (by decide) ⟨(sign_at_index hs 2 (0,5,6) true (by decide +kernel)), (sign_at_index hs 71 (5,1,6) true (by decide +kernel)), (sign_at_index hs 72 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (0,5,9) true (by decide +kernel)), (sign_at_index hs 89 (5,1,9) true (by decide +kernel)), (sign_at_index hs 90 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 8 1 6 9 (by decide) ⟨(sign_at_index hs 14 (0,8,6) true (by decide +kernel)), (sign_at_index hs 99 (8,1,6) true (by decide +kernel)), (sign_at_index hs 72 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 13 (0,8,9) true (by decide +kernel)), (sign_at_index hs 25 (8,1,9) true (by decide +kernel)), (sign_at_index hs 90 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 9 1 6 (by decide) ⟨(sign_at_index hs 9 (0,9,6) true (by decide +kernel)), (sign_at_index hs 101 (9,1,6) true (by decide +kernel)), (sign_at_index hs 72 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 6 7 8 (by decide) ⟨(sign_at_index hs 75 (3,4,7) true (by decide +kernel)), (sign_at_index hs 45 (4,6,7) true (by decide +kernel)), (sign_at_index hs 43 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 81 (3,4,8) true (by decide +kernel)), (sign_at_index hs 16 (4,6,8) true (by decide +kernel)), (sign_at_index hs 100 (6,3,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 8 1 9 (by decide) ⟨(sign_at_index hs 26 (3,8,9) true (by decide +kernel)), (sign_at_index hs 25 (8,1,9) true (by decide +kernel)), (sign_at_index hs 94 (1,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 3) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 1 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 10 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 13 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 20 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 21 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 22 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 23 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 24 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 25 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 26 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 27 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 4 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 8 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 9 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hmix.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 2 5 1 6 9 (by decide) ⟨(sign_at_index hs 49 (0,2,5) true (by decide +kernel)), (sign_at_index hs 62 (2,5,1) true (by decide +kernel)), (sign_at_index hs 56 (5,1,0) true (by decide +kernel)), (sign_at_index hs 50 (1,0,2) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 67 (0,2,6) true (by decide +kernel)), (sign_at_index hs 39 (2,5,6) true (by decide +kernel)), (sign_at_index hs 71 (5,1,6) true (by decide +kernel)), (sign_at_index hs 72 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 85 (0,2,9) true (by decide +kernel)), (sign_at_index hs 6 (2,5,9) true (by decide +kernel)), (sign_at_index hs 89 (5,1,9) true (by decide +kernel)), (sign_at_index hs 90 (1,0,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 5 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 9 1 6 7 (by decide) ⟨(sign_at_index hs 106 (3,9,7) true (by decide +kernel)), (sign_at_index hs 105 (9,1,7) true (by decide +kernel)), (sign_at_index hs 44 (1,6,7) true (by decide +kernel)), (sign_at_index hs 43 (6,3,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 9 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 1 6 8 9 (by decide) ⟨(sign_at_index hs 89 (5,1,9) true (by decide +kernel)), (sign_at_index hs 101 (1,6,9) true (by decide +kernel)), (sign_at_index hs 20 (6,8,9) true (by decide +kernel)), (sign_at_index hs 28 (8,5,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 5 1 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 5 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 3 8 1 6 7 9 (by decide)
        ⟨(sign_at_index hs 93 (3,8,1) true (by decide +kernel)), (sign_at_index hs 99 (8,1,6) true (by decide +kernel)), (sign_at_index hs 91 (1,6,3) true (by decide +kernel)), (sign_at_index hs 100 (6,3,8) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 104 (3,8,7) true (by decide +kernel)), (sign_at_index hs 103 (8,1,7) true (by decide +kernel)), (sign_at_index hs 44 (1,6,7) true (by decide +kernel)), (sign_at_index hs 43 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 26 (3,8,9) true (by decide +kernel)), (sign_at_index hs 25 (8,1,9) true (by decide +kernel)), (sign_at_index hs 101 (1,6,9) true (by decide +kernel)), (sign_at_index hs 102 (6,3,9) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 22 (8,6,7) true (by decide +kernel)) (sign_at_index hs 20 (8,6,9) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 92 (3,1,7) true (by decide +kernel)) (sign_at_index hs 94 (3,1,9) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 8) (V 7) (V 9) - sarea (V 6) (V 7) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .weakMixed 3 8 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 1 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 8 7 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 6 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 47 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 5 6 (by decide) (by decide) (by decide) true (sign_at_index hs 2 (0,5,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 0 (0,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 72 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 14 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 9 (0,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 58 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 97 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 15 (2,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 81 (3,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 94 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 66 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 82 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 88 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 1 9 (by decide) (by decide) (by decide) true (sign_at_index hs 23 (4,1,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 16 (4,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 11 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 27 (4,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 17 (5,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 12 (5,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 28 (5,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 101 (1,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 25 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 6 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 22 (6,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 6 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 20 (6,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0451 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0451) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0451_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0451, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 3 8 6 7 (by decide) ⟨(sign_at_index hs 91 (0,3,6) true (by decide +kernel)), (sign_at_index hs 96 (3,8,6) true (by decide +kernel)), (sign_at_index hs 6 (8,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 92 (0,3,7) true (by decide +kernel)), (sign_at_index hs 100 (3,8,7) true (by decide +kernel)), (sign_at_index hs 5 (8,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 3 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 3 9 6 7 (by decide) ⟨(sign_at_index hs 91 (0,3,6) true (by decide +kernel)), (sign_at_index hs 98 (3,9,6) true (by decide +kernel)), (sign_at_index hs 3 (9,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 92 (0,3,7) true (by decide +kernel)), (sign_at_index hs 102 (3,9,7) true (by decide +kernel)), (sign_at_index hs 2 (9,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 7 8 6 (by decide) ⟨(sign_at_index hs 37 (0,7,6) true (by decide +kernel)), (sign_at_index hs 20 (7,8,6) true (by decide +kernel)), (sign_at_index hs 6 (8,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 7 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 1 6 7 (by decide) ⟨(sign_at_index hs 88 (3,1,7) true (by decide +kernel)), (sign_at_index hs 40 (1,6,7) true (by decide +kernel)), (sign_at_index hs 39 (6,3,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 8 1 9 (by decide) ⟨(sign_at_index hs 22 (3,8,9) true (by decide +kernel)), (sign_at_index hs 21 (8,1,9) true (by decide +kernel)), (sign_at_index hs 90 (1,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 3) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 9 8 (by decide) ⟨(sign_at_index hs 78 (4,5,8) true (by decide +kernel)), (sign_at_index hs 24 (5,9,8) true (by decide +kernel)), (sign_at_index hs 23 (9,4,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 4 5 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 1 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 10 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 13 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 16 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 17 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 18 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 19 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 20 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 21 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 22 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 23 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 24 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 25 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 26 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 27 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 3 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 4 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 8 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 9 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hmix.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 4 6 7 (by decide) ⟨(sign_at_index hs 70 (2,3,7) true (by decide +kernel)), (sign_at_index hs 71 (3,4,7) true (by decide +kernel)), (sign_at_index hs 41 (4,6,7) true (by decide +kernel)), (sign_at_index hs 38 (6,2,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 2 3 4 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        3 4 5 6 7 8 (by decide) ⟨(sign_at_index hs 59 (3,4,5) true (by decide +kernel)), (sign_at_index hs 66 (4,5,6) true (by decide +kernel)), (sign_at_index hs 32 (5,6,3) true (by decide +kernel)), (sign_at_index hs 65 (6,3,4) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 71 (3,4,7) true (by decide +kernel)), (sign_at_index hs 72 (4,5,7) true (by decide +kernel)), (sign_at_index hs 42 (5,6,7) true (by decide +kernel)), (sign_at_index hs 39 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 77 (3,4,8) true (by decide +kernel)), (sign_at_index hs 78 (4,5,8) true (by decide +kernel)), (sign_at_index hs 9 (5,6,8) true (by decide +kernel)), (sign_at_index hs 96 (6,3,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 4 5 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 9 6 7 (by decide) ⟨(sign_at_index hs 71 (3,4,7) true (by decide +kernel)), (sign_at_index hs 12 (4,9,7) true (by decide +kernel)), (sign_at_index hs 19 (9,6,7) true (by decide +kernel)), (sign_at_index hs 39 (6,3,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 4 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 9 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 8 1 7 9 (by decide) ⟨(sign_at_index hs 22 (3,8,9) true (by decide +kernel)), (sign_at_index hs 21 (8,1,9) true (by decide +kernel)), (sign_at_index hs 101 (1,7,9) true (by decide +kernel)), (sign_at_index hs 102 (7,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 8 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 9 1 6 7 (by decide) ⟨(sign_at_index hs 102 (3,9,7) true (by decide +kernel)), (sign_at_index hs 101 (9,1,7) true (by decide +kernel)), (sign_at_index hs 40 (1,6,7) true (by decide +kernel)), (sign_at_index hs 39 (6,3,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 9 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 6 7 8 (by decide) ⟨(sign_at_index hs 78 (4,5,8) true (by decide +kernel)), (sign_at_index hs 9 (5,6,8) true (by decide +kernel)), (sign_at_index hs 20 (6,7,8) true (by decide +kernel)), (sign_at_index hs 10 (7,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 4 5 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 4 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_first 3 8 1 6 7 9 (by decide)
        ⟨(sign_at_index hs 89 (3,8,1) true (by decide +kernel)), (sign_at_index hs 95 (8,1,6) true (by decide +kernel)), (sign_at_index hs 87 (1,6,3) true (by decide +kernel)), (sign_at_index hs 96 (6,3,8) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 100 (3,8,7) true (by decide +kernel)), (sign_at_index hs 99 (8,1,7) true (by decide +kernel)), (sign_at_index hs 40 (1,6,7) true (by decide +kernel)), (sign_at_index hs 39 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 22 (3,8,9) true (by decide +kernel)), (sign_at_index hs 21 (8,1,9) true (by decide +kernel)), (sign_at_index hs 97 (1,6,9) true (by decide +kernel)), (sign_at_index hs 98 (6,3,9) true (by decide +kernel))⟩
        (mul_neg_of_neg_of_pos (sign_at_index hs 88 (1,3,7) false (by decide +kernel)) (sign_at_index hs 90 (1,3,9) true (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 20 (8,6,7) true (by decide +kernel)) (sign_at_index hs 18 (8,6,9) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 3) (V 7) (V 9) - sarea (V 1) (V 7) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true, Bool.false_eq_true, ite_false]
      rw [eval_det_at .weakMixed 3 8 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 1 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 7 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 1 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 3 8 1 6 7 9 (by decide)
        ⟨(sign_at_index hs 89 (3,8,1) true (by decide +kernel)), (sign_at_index hs 95 (8,1,6) true (by decide +kernel)), (sign_at_index hs 87 (1,6,3) true (by decide +kernel)), (sign_at_index hs 96 (6,3,8) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 100 (3,8,7) true (by decide +kernel)), (sign_at_index hs 99 (8,1,7) true (by decide +kernel)), (sign_at_index hs 40 (1,6,7) true (by decide +kernel)), (sign_at_index hs 39 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 22 (3,8,9) true (by decide +kernel)), (sign_at_index hs 21 (8,1,9) true (by decide +kernel)), (sign_at_index hs 97 (1,6,9) true (by decide +kernel)), (sign_at_index hs 98 (6,3,9) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 20 (8,6,7) true (by decide +kernel)) (sign_at_index hs 18 (8,6,9) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 88 (3,1,7) true (by decide +kernel)) (sign_at_index hs 90 (3,1,9) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 8) (V 7) (V 9) - sarea (V 6) (V 7) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .weakMixed 3 8 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 1 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 8 7 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 6 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 43 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 63 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 5 6 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (0,5,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 5 8 (by decide) (by decide) (by decide) false (sign_at_index hs 1 (0,5,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 37 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 6 (0,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 3 (0,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 2 (0,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 54 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 70 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 8 (by decide) (by decide) (by decide) true (sign_at_index hs 76 (2,3,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 93 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 38 (2,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 25 (2,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 17 (2,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 59 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 7 (by decide) (by decide) (by decide) true (sign_at_index hs 71 (3,4,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 88 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 90 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 39 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 100 (3,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 102 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 78 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 84 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 41 (4,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 13 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 23 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 79 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 1 9 (by decide) (by decide) (by decide) true (sign_at_index hs 85 (5,1,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 9 (5,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 24 (5,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 101 (1,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 21 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 6 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 20 (6,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 6 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 18 (6,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0452 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0452) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0452_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0452, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        5 1 6 8 9 (by decide) ⟨(sign_at_index hs 83 (5,1,8) true (by decide +kernel)), (sign_at_index hs 99 (1,6,8) true (by decide +kernel)), (sign_at_index hs 13 (6,5,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 89 (5,1,9) true (by decide +kernel)), (sign_at_index hs 101 (1,6,9) true (by decide +kernel)), (sign_at_index hs 6 (6,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 5 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        5 1 7 8 9 (by decide) ⟨(sign_at_index hs 83 (5,1,8) true (by decide +kernel)), (sign_at_index hs 103 (1,7,8) true (by decide +kernel)), (sign_at_index hs 3 (7,5,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 89 (5,1,9) true (by decide +kernel)), (sign_at_index hs 105 (1,7,9) true (by decide +kernel)), (sign_at_index hs 2 (7,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 5 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 1 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 10 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 13 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 16 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 17 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 18 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 19 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 3 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 8 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 9 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hmix.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 47 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 67 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 73 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 96 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 41 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 97 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 42 (2,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 63 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 92 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 43 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0453 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0453) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0453_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0453, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 2 1 6 (by decide) ⟨(sign_at_index hs 61 (0,2,6) true (by decide +kernel)), (sign_at_index hs 91 (2,1,6) true (by decide +kernel)), (sign_at_index hs 66 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 2 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 6 (by decide) ⟨(sign_at_index hs 3 (0,4,6) true (by decide +kernel)), (sign_at_index hs 26 (4,1,6) true (by decide +kernel)), (sign_at_index hs 66 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 8 1 6 9 (by decide) ⟨(sign_at_index hs 4 (0,8,6) true (by decide +kernel)), (sign_at_index hs 93 (8,1,6) true (by decide +kernel)), (sign_at_index hs 66 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 1 (0,8,9) true (by decide +kernel)), (sign_at_index hs 19 (8,1,9) true (by decide +kernel)), (sign_at_index hs 84 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 8 1 9 (by decide) ⟨(sign_at_index hs 15 (2,8,9) true (by decide +kernel)), (sign_at_index hs 19 (8,1,9) true (by decide +kernel)), (sign_at_index hs 27 (1,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 6 7 (by decide) ⟨(sign_at_index hs 69 (3,4,7) true (by decide +kernel)), (sign_at_index hs 39 (4,6,7) true (by decide +kernel)), (sign_at_index hs 37 (6,3,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 9 8 (by decide) ⟨(sign_at_index hs 76 (4,5,8) true (by decide +kernel)), (sign_at_index hs 22 (5,9,8) true (by decide +kernel)), (sign_at_index hs 21 (9,4,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 4 5 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 1 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 10 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 13 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 16 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 17 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 18 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 20 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 21 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 22 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 23 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 24 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 25 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 26 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 27 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 3 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 4 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 8 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 9 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hmix.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 3 5 1 6 7 (by decide) ⟨(sign_at_index hs 46 (0,3,5) true (by decide +kernel)), (sign_at_index hs 59 (3,5,1) true (by decide +kernel)), (sign_at_index hs 50 (5,1,0) true (by decide +kernel)), (sign_at_index hs 47 (1,0,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 89 (0,3,6) true (by decide +kernel)), (sign_at_index hs 30 (3,5,6) true (by decide +kernel)), (sign_at_index hs 65 (5,1,6) true (by decide +kernel)), (sign_at_index hs 66 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 90 (0,3,7) true (by decide +kernel)), (sign_at_index hs 29 (3,5,7) true (by decide +kernel)), (sign_at_index hs 71 (5,1,7) true (by decide +kernel)), (sign_at_index hs 72 (1,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 3 5 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 41 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 61 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 48 (0,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 66 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 1 (0,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 52 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 68 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 9 (2,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 91 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 15 (2,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 57 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 75 (3,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 81 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 85 (3,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 88 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 100 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 20 (3,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 76 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 6 (4,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 11 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 21 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 7 (5,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 22 (5,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 19 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 6 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 16 (6,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

end

end Heilbronn.Ten.SixBoundary.ExactHull
