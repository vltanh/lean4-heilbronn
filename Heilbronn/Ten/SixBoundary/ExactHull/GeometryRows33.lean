module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData07
public import Heilbronn.Ten.SixBoundary.ExactHull.Tables33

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

theorem geometryN0488 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0488) : False := by
  have p := q.lower
  have hbox := q.mixed_box hP hQ
  have hfloor := mixed_support_area p.anchors p.clearance (by decide)
    p.lowerP p.lowerQ hP hQ
  have hsums := q.diagonal_sums .mixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0488_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0488, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 3 8 6 7 (by decide) ⟨(sign_at_index hs 103 (0,3,6) true (by decide +kernel)), (sign_at_index hs 108 (3,8,6) true (by decide +kernel)), (sign_at_index hs 23 (8,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 104 (0,3,7) true (by decide +kernel)), (sign_at_index hs 112 (3,8,7) true (by decide +kernel)), (sign_at_index hs 13 (8,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 3 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 7 8 6 (by decide) ⟨(sign_at_index hs 49 (0,7,6) true (by decide +kernel)), (sign_at_index hs 28 (7,8,6) true (by decide +kernel)), (sign_at_index hs 23 (8,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 7 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 7 (by decide) ⟨(sign_at_index hs 82 (2,3,7) true (by decide +kernel)), (sign_at_index hs 43 (3,5,7) true (by decide +kernel)), (sign_at_index hs 2 (5,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 9 7 (by decide) ⟨(sign_at_index hs 82 (2,3,7) true (by decide +kernel)), (sign_at_index hs 114 (3,9,7) true (by decide +kernel)), (sign_at_index hs 5 (9,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 6 7 9 (by decide) ⟨(sign_at_index hs 83 (3,4,7) true (by decide +kernel)), (sign_at_index hs 53 (4,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 95 (3,4,9) true (by decide +kernel)), (sign_at_index hs 11 (4,6,9) true (by decide +kernel)), (sign_at_index hs 110 (6,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 1 6 7 (by decide) ⟨(sign_at_index hs 100 (3,1,7) true (by decide +kernel)), (sign_at_index hs 52 (1,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 9 6 7 (by decide) ⟨(sign_at_index hs 114 (3,9,7) true (by decide +kernel)), (sign_at_index hs 27 (9,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 3) (V 6) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 1 9 8 (by decide) ⟨(sign_at_index hs 91 (5,1,8) true (by decide +kernel)), (sign_at_index hs 33 (1,9,8) true (by decide +kernel)), (sign_at_index hs 36 (9,5,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 5 1 9 (by decide) (by decide) (by decide)]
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
        0 2 3 9 7 (by decide) ⟨(sign_at_index hs 81 (0,2,7) true (by decide +kernel)), (sign_at_index hs 82 (2,3,7) true (by decide +kernel)), (sign_at_index hs 114 (3,9,7) true (by decide +kernel)), (sign_at_index hs 4 (9,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 0 2 3 (by decide) (by decide) (by decide), eval_det_at .mixed 0 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 2 5 1 6 8 (by decide) ⟨(sign_at_index hs 57 (0,2,5) true (by decide +kernel)), (sign_at_index hs 70 (2,5,1) true (by decide +kernel)), (sign_at_index hs 64 (5,1,0) true (by decide +kernel)), (sign_at_index hs 58 (1,0,2) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 75 (0,2,6) true (by decide +kernel)), (sign_at_index hs 47 (2,5,6) true (by decide +kernel)), (sign_at_index hs 79 (5,1,6) true (by decide +kernel)), (sign_at_index hs 80 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 87 (0,2,8) true (by decide +kernel)), (sign_at_index hs 19 (2,5,8) true (by decide +kernel)), (sign_at_index hs 91 (5,1,8) true (by decide +kernel)), (sign_at_index hs 92 (1,0,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 0 2 5 (by decide) (by decide) (by decide), eval_det_at .mixed 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 7 9 (by decide) ⟨(sign_at_index hs 95 (3,4,9) true (by decide +kernel)), (sign_at_index hs 96 (4,5,9) true (by decide +kernel)), (sign_at_index hs 7 (5,7,9) true (by decide +kernel)), (sign_at_index hs 114 (7,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 3 4 5 (by decide) (by decide) (by decide), eval_det_at .mixed 3 5 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 8 7 9 (by decide) ⟨(sign_at_index hs 95 (3,4,9) true (by decide +kernel)), (sign_at_index hs 35 (4,8,9) true (by decide +kernel)), (sign_at_index hs 29 (8,7,9) true (by decide +kernel)), (sign_at_index hs 114 (7,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 3 4 8 (by decide) (by decide) (by decide), eval_det_at .mixed 3 8 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 9 8 (by decide) ⟨(sign_at_index hs 90 (4,5,8) true (by decide +kernel)), (sign_at_index hs 91 (5,1,8) true (by decide +kernel)), (sign_at_index hs 33 (1,9,8) true (by decide +kernel)), (sign_at_index hs 35 (9,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 5 1 (by decide) (by decide) (by decide), eval_det_at .mixed 4 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 1 7 9 8 (by decide) ⟨(sign_at_index hs 91 (5,1,8) true (by decide +kernel)), (sign_at_index hs 111 (1,7,8) true (by decide +kernel)), (sign_at_index hs 29 (7,9,8) true (by decide +kernel)), (sign_at_index hs 36 (9,5,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 5 1 7 (by decide) (by decide) (by decide), eval_det_at .mixed 5 7 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 3 5 1 6 7 8 (by decide)
        ⟨(sign_at_index hs 73 (3,5,1) true (by decide +kernel)), (sign_at_index hs 79 (5,1,6) true (by decide +kernel)), (sign_at_index hs 99 (1,6,3) true (by decide +kernel)), (sign_at_index hs 44 (6,3,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 43 (3,5,7) true (by decide +kernel)), (sign_at_index hs 85 (5,1,7) true (by decide +kernel)), (sign_at_index hs 52 (1,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 18 (3,5,8) true (by decide +kernel)), (sign_at_index hs 91 (5,1,8) true (by decide +kernel)), (sign_at_index hs 107 (1,6,8) true (by decide +kernel)), (sign_at_index hs 108 (6,3,8) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 54 (5,6,7) true (by decide +kernel)) (sign_at_index hs 26 (5,6,8) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 100 (3,1,7) true (by decide +kernel)) (sign_at_index hs 101 (3,1,8) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 5) (V 7) (V 8) - sarea (V 6) (V 7) (V 8))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .mixed 3 5 1 (by decide) (by decide) (by decide), eval_det_at .mixed 3 1 6 (by decide) (by decide) (by decide), eval_det_at .mixed 5 7 8 (by decide) (by decide) (by decide), eval_det_at .mixed 6 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 55 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 4 (by decide) (by decide) (by decide) true (sign_at_index hs 56 (0,2,4) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 75 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 104 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 63 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 80 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 49 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 23 (0,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 9 (0,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 5 7 (by decide) (by decide) (by decide) false (sign_at_index hs 2 (2,5,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 5 9 (by decide) (by decide) (by decide) false (sign_at_index hs 0 (2,5,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 105 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 24 (2,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 5 (2,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 7 (by decide) (by decide) (by decide) true (sign_at_index hs 83 (3,4,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 95 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 18 (3,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 100 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 51 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 112 (3,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 114 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 34 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 74 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 90 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 96 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 1 9 (by decide) (by decide) (by decide) true (sign_at_index hs 8 (4,1,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 11 (4,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 6 (4,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 35 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 91 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 26 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 12 (5,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 7 (5,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 36 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 33 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 6 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 27 (6,7,9) true (by decide +kernel))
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

theorem geometryN0489 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0489) : False := by
  have p := q.lower
  have hbox := q.mixed_box hP hQ
  have hfloor := mixed_support_area p.anchors p.clearance (by decide)
    p.lowerP p.lowerQ hP hQ
  have hsums := q.diagonal_sums .mixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0489_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0489, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 6 7 9 (by decide) ⟨(sign_at_index hs 80 (3,4,7) true (by decide +kernel)), (sign_at_index hs 50 (4,6,7) true (by decide +kernel)), (sign_at_index hs 48 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 92 (3,4,9) true (by decide +kernel)), (sign_at_index hs 8 (4,6,9) true (by decide +kernel)), (sign_at_index hs 107 (6,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 1 6 7 (by decide) ⟨(sign_at_index hs 97 (3,1,7) true (by decide +kernel)), (sign_at_index hs 49 (1,6,7) true (by decide +kernel)), (sign_at_index hs 48 (6,3,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 9 6 7 (by decide) ⟨(sign_at_index hs 111 (3,9,7) true (by decide +kernel)), (sign_at_index hs 24 (9,6,7) true (by decide +kernel)), (sign_at_index hs 48 (6,3,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 3) (V 6) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 6 7 9 (by decide) ⟨(sign_at_index hs 8 (4,6,9) true (by decide +kernel)), (sign_at_index hs 24 (6,7,9) true (by decide +kernel)), (sign_at_index hs 3 (7,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 4 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        5 1 7 8 9 (by decide) ⟨(sign_at_index hs 88 (5,1,8) true (by decide +kernel)), (sign_at_index hs 108 (1,7,8) true (by decide +kernel)), (sign_at_index hs 13 (7,5,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 94 (5,1,9) true (by decide +kernel)), (sign_at_index hs 110 (1,7,9) true (by decide +kernel)), (sign_at_index hs 4 (7,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 5 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 1 9 8 (by decide) ⟨(sign_at_index hs 88 (5,1,8) true (by decide +kernel)), (sign_at_index hs 30 (1,9,8) true (by decide +kernel)), (sign_at_index hs 33 (9,5,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 5 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 6 7 9 (by decide) ⟨(sign_at_index hs 9 (5,6,9) true (by decide +kernel)), (sign_at_index hs 24 (6,7,9) true (by decide +kernel)), (sign_at_index hs 4 (7,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 5 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 8 7 9 (by decide) ⟨(sign_at_index hs 33 (5,8,9) true (by decide +kernel)), (sign_at_index hs 26 (8,7,9) true (by decide +kernel)), (sign_at_index hs 4 (7,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 5 7 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 5) (V 7) (V 8)] at hf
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
        0 3 9 6 7 (by decide) ⟨(sign_at_index hs 101 (0,3,7) true (by decide +kernel)), (sign_at_index hs 111 (3,9,7) true (by decide +kernel)), (sign_at_index hs 24 (9,6,7) true (by decide +kernel)), (sign_at_index hs 46 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 0 3 9 (by decide) (by decide) (by decide), eval_det_at .mixed 0 9 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 3 9 8 6 7 (by decide) ⟨(sign_at_index hs 42 (0,3,9) true (by decide +kernel)), (sign_at_index hs 31 (3,9,8) true (by decide +kernel)), (sign_at_index hs 29 (9,8,0) true (by decide +kernel)), (sign_at_index hs 43 (8,0,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 100 (0,3,6) true (by decide +kernel)), (sign_at_index hs 107 (3,9,6) true (by decide +kernel)), (sign_at_index hs 27 (9,8,6) true (by decide +kernel)), (sign_at_index hs 20 (8,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 101 (0,3,7) true (by decide +kernel)), (sign_at_index hs 111 (3,9,7) true (by decide +kernel)), (sign_at_index hs 26 (9,8,7) true (by decide +kernel)), (sign_at_index hs 10 (8,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 0 3 9 (by decide) (by decide) (by decide), eval_det_at .mixed 0 9 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 3 4 8 7 9 (by decide) ⟨(sign_at_index hs 62 (2,3,4) true (by decide +kernel)), (sign_at_index hs 86 (3,4,8) true (by decide +kernel)), (sign_at_index hs 18 (4,8,2) true (by decide +kernel)), (sign_at_index hs 85 (8,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 79 (2,3,7) true (by decide +kernel)), (sign_at_index hs 80 (3,4,7) true (by decide +kernel)), (sign_at_index hs 12 (4,8,7) true (by decide +kernel)), (sign_at_index hs 11 (8,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 91 (2,3,9) true (by decide +kernel)), (sign_at_index hs 92 (3,4,9) true (by decide +kernel)), (sign_at_index hs 32 (4,8,9) true (by decide +kernel)), (sign_at_index hs 28 (8,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 2 3 4 (by decide) (by decide) (by decide), eval_det_at .mixed 2 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 9 6 7 (by decide) ⟨(sign_at_index hs 79 (2,3,7) true (by decide +kernel)), (sign_at_index hs 111 (3,9,7) true (by decide +kernel)), (sign_at_index hs 24 (9,6,7) true (by decide +kernel)), (sign_at_index hs 47 (6,2,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 2 3 9 (by decide) (by decide) (by decide), eval_det_at .mixed 2 9 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 3 5 1 6 7 8 (by decide)
        ⟨(sign_at_index hs 70 (3,5,1) true (by decide +kernel)), (sign_at_index hs 76 (5,1,6) true (by decide +kernel)), (sign_at_index hs 96 (1,6,3) true (by decide +kernel)), (sign_at_index hs 41 (6,3,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 40 (3,5,7) true (by decide +kernel)), (sign_at_index hs 82 (5,1,7) true (by decide +kernel)), (sign_at_index hs 49 (1,6,7) true (by decide +kernel)), (sign_at_index hs 48 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 15 (3,5,8) true (by decide +kernel)), (sign_at_index hs 88 (5,1,8) true (by decide +kernel)), (sign_at_index hs 104 (1,6,8) true (by decide +kernel)), (sign_at_index hs 105 (6,3,8) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 51 (5,6,7) true (by decide +kernel)) (sign_at_index hs 23 (5,6,8) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 97 (3,1,7) true (by decide +kernel)) (sign_at_index hs 98 (3,1,8) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 5) (V 7) (V 8) - sarea (V 6) (V 7) (V 8))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .mixed 3 5 1 (by decide) (by decide) (by decide), eval_det_at .mixed 3 1 6 (by decide) (by decide) (by decide), eval_det_at .mixed 5 7 8 (by decide) (by decide) (by decide), eval_det_at .mixed 6 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 52 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 72 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 78 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 101 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 60 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 77 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 46 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 20 (0,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 6 (0,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 63 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 79 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 102 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 11 (2,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 2 (2,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 68 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 7 (by decide) (by decide) (by decide) true (sign_at_index hs 80 (3,4,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 97 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 99 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 48 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 109 (3,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 111 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 31 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 87 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 93 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 8 (4,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 3 (4,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 88 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (5,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 49 (1,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 108 (1,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 110 (1,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 30 (1,8,9) false (by decide +kernel))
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

theorem geometryN0490 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0490) : False := by
  have p := q.lower
  have hbox := q.mixed_box hP hQ
  have hfloor := mixed_support_area p.anchors p.clearance (by decide)
    p.lowerP p.lowerQ hP hQ
  have hsums := q.diagonal_sums .mixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0490_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0490, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 3 4 7 9 (by decide) ⟨(sign_at_index hs 104 (0,3,7) true (by decide +kernel)), (sign_at_index hs 83 (3,4,7) true (by decide +kernel)), (sign_at_index hs 3 (4,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 45 (0,3,9) true (by decide +kernel)), (sign_at_index hs 95 (3,4,9) true (by decide +kernel)), (sign_at_index hs 1 (4,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 3 4 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 3 1 6 7 (by decide) ⟨(sign_at_index hs 103 (0,3,6) true (by decide +kernel)), (sign_at_index hs 99 (3,1,6) true (by decide +kernel)), (sign_at_index hs 80 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 104 (0,3,7) true (by decide +kernel)), (sign_at_index hs 100 (3,1,7) true (by decide +kernel)), (sign_at_index hs 86 (1,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 3 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 3 8 6 7 (by decide) ⟨(sign_at_index hs 103 (0,3,6) true (by decide +kernel)), (sign_at_index hs 108 (3,8,6) true (by decide +kernel)), (sign_at_index hs 23 (8,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 104 (0,3,7) true (by decide +kernel)), (sign_at_index hs 112 (3,8,7) true (by decide +kernel)), (sign_at_index hs 13 (8,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 3 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 6 7 9 (by decide) ⟨(sign_at_index hs 83 (3,4,7) true (by decide +kernel)), (sign_at_index hs 53 (4,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 95 (3,4,9) true (by decide +kernel)), (sign_at_index hs 11 (4,6,9) true (by decide +kernel)), (sign_at_index hs 110 (6,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 1 6 7 (by decide) ⟨(sign_at_index hs 100 (3,1,7) true (by decide +kernel)), (sign_at_index hs 52 (1,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 1 6 (by decide) (by decide) (by decide)]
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
        0 2 9 6 7 (by decide) ⟨(sign_at_index hs 81 (0,2,7) true (by decide +kernel)), (sign_at_index hs 5 (2,9,7) true (by decide +kernel)), (sign_at_index hs 27 (9,6,7) true (by decide +kernel)), (sign_at_index hs 49 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 0 2 9 (by decide) (by decide) (by decide), eval_det_at .mixed 0 9 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 9 8 (by decide) ⟨(sign_at_index hs 90 (4,5,8) true (by decide +kernel)), (sign_at_index hs 91 (5,1,8) true (by decide +kernel)), (sign_at_index hs 33 (1,9,8) true (by decide +kernel)), (sign_at_index hs 35 (9,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 5 1 (by decide) (by decide) (by decide), eval_det_at .mixed 4 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 0 2 9 1 6 7 (by decide)
        ⟨(sign_at_index hs 93 (0,2,9) true (by decide +kernel)), (sign_at_index hs 41 (2,9,1) true (by decide +kernel)), (sign_at_index hs 98 (9,1,0) true (by decide +kernel)), (sign_at_index hs 58 (1,0,2) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 75 (0,2,6) true (by decide +kernel)), (sign_at_index hs 10 (2,9,6) true (by decide +kernel)), (sign_at_index hs 109 (9,1,6) true (by decide +kernel)), (sign_at_index hs 80 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 81 (0,2,7) true (by decide +kernel)), (sign_at_index hs 5 (2,9,7) true (by decide +kernel)), (sign_at_index hs 113 (9,1,7) true (by decide +kernel)), (sign_at_index hs 86 (1,0,7) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 105 (2,1,6) true (by decide +kernel)) (sign_at_index hs 106 (2,1,7) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 9 (0,9,6) true (by decide +kernel)) (sign_at_index hs 4 (0,9,7) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 2) (V 6) (V 7) - sarea (V 1) (V 6) (V 7))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .mixed 0 2 9 (by decide) (by decide) (by decide), eval_det_at .mixed 0 9 1 (by decide) (by decide) (by decide), eval_det_at .mixed 2 6 7 (by decide) (by decide) (by decide), eval_det_at .mixed 1 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 0 2 9 8 6 7 (by decide)
        ⟨(sign_at_index hs 93 (0,2,9) true (by decide +kernel)), (sign_at_index hs 31 (2,9,8) true (by decide +kernel)), (sign_at_index hs 32 (9,8,0) true (by decide +kernel)), (sign_at_index hs 87 (8,0,2) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 75 (0,2,6) true (by decide +kernel)), (sign_at_index hs 10 (2,9,6) true (by decide +kernel)), (sign_at_index hs 30 (9,8,6) true (by decide +kernel)), (sign_at_index hs 23 (8,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 81 (0,2,7) true (by decide +kernel)), (sign_at_index hs 5 (2,9,7) true (by decide +kernel)), (sign_at_index hs 29 (9,8,7) true (by decide +kernel)), (sign_at_index hs 13 (8,0,7) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 24 (2,8,6) true (by decide +kernel)) (sign_at_index hs 14 (2,8,7) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 9 (0,9,6) true (by decide +kernel)) (sign_at_index hs 4 (0,9,7) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 2) (V 6) (V 7) - sarea (V 8) (V 6) (V 7))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .mixed 0 2 9 (by decide) (by decide) (by decide), eval_det_at .mixed 0 9 8 (by decide) (by decide) (by decide), eval_det_at .mixed 2 6 7 (by decide) (by decide) (by decide), eval_det_at .mixed 8 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 55 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 75 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 63 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 80 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 49 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 23 (0,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 9 (0,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 4 (0,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 82 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 106 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 50 (2,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 14 (2,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 5 (2,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 95 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 100 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 51 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 112 (3,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 114 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 6 (by decide) (by decide) (by decide) true (sign_at_index hs 78 (4,5,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 90 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 96 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 6 (4,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 35 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 91 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 26 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 16 (5,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 52 (1,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 107 (1,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 111 (1,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 33 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 6 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 27 (6,7,9) true (by decide +kernel))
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

theorem geometryN0491 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0491) : False := by
  have p := q.lower
  have hbox := q.mixed_box hP hQ
  have hfloor := mixed_support_area p.anchors p.clearance (by decide)
    p.lowerP p.lowerQ hP hQ
  have hsums := q.diagonal_sums .mixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0491_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0491, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 4 6 7 9 (by decide) ⟨(sign_at_index hs 2 (2,4,7) true (by decide +kernel)), (sign_at_index hs 53 (4,6,7) true (by decide +kernel)), (sign_at_index hs 50 (6,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (2,4,9) true (by decide +kernel)), (sign_at_index hs 11 (4,6,9) true (by decide +kernel)), (sign_at_index hs 10 (6,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 4 8 7 9 (by decide) ⟨(sign_at_index hs 2 (2,4,7) true (by decide +kernel)), (sign_at_index hs 15 (4,8,7) true (by decide +kernel)), (sign_at_index hs 14 (8,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (2,4,9) true (by decide +kernel)), (sign_at_index hs 35 (4,8,9) true (by decide +kernel)), (sign_at_index hs 31 (8,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 7 9 (by decide) ⟨(sign_at_index hs 96 (4,5,9) true (by decide +kernel)), (sign_at_index hs 7 (5,7,9) true (by decide +kernel)), (sign_at_index hs 6 (7,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 4 5 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 1 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 10 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 16 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 18 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 19 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 20 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 22 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 23 (by decide)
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
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 7 1 6 (by decide) ⟨(sign_at_index hs 75 (0,2,6) true (by decide +kernel)), (sign_at_index hs 50 (2,7,6) true (by decide +kernel)), (sign_at_index hs 52 (7,1,6) true (by decide +kernel)), (sign_at_index hs 80 (1,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 0 2 7 (by decide) (by decide) (by decide), eval_det_at .mixed 0 7 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 8 1 7 (by decide) ⟨(sign_at_index hs 82 (2,3,7) true (by decide +kernel)), (sign_at_index hs 112 (3,8,7) true (by decide +kernel)), (sign_at_index hs 111 (8,1,7) true (by decide +kernel)), (sign_at_index hs 106 (1,2,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 2 3 8 (by decide) (by decide) (by decide), eval_det_at .mixed 2 8 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 4 5 8 7 9 (by decide) ⟨(sign_at_index hs 68 (2,4,5) true (by decide +kernel)), (sign_at_index hs 90 (4,5,8) true (by decide +kernel)), (sign_at_index hs 19 (5,8,2) true (by decide +kernel)), (sign_at_index hs 21 (8,2,4) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 2 (2,4,7) true (by decide +kernel)), (sign_at_index hs 84 (4,5,7) true (by decide +kernel)), (sign_at_index hs 16 (5,8,7) true (by decide +kernel)), (sign_at_index hs 14 (8,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (2,4,9) true (by decide +kernel)), (sign_at_index hs 96 (4,5,9) true (by decide +kernel)), (sign_at_index hs 36 (5,8,9) true (by decide +kernel)), (sign_at_index hs 31 (8,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 2 4 5 (by decide) (by decide) (by decide), eval_det_at .mixed 2 5 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 8 1 6 7 (by decide) ⟨(sign_at_index hs 112 (3,8,7) true (by decide +kernel)), (sign_at_index hs 111 (8,1,7) true (by decide +kernel)), (sign_at_index hs 52 (1,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 3 8 1 (by decide) (by decide) (by decide), eval_det_at .mixed 3 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 55 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 4 (by decide) (by decide) (by decide) true (sign_at_index hs 56 (0,2,4) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 75 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 103 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 63 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 23 (0,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 76 (2,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 68 (2,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 4 7 (by decide) (by decide) (by decide) true (sign_at_index hs 2 (2,4,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 8 (by decide) (by decide) (by decide) false (sign_at_index hs 42 (2,1,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 51 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 90 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 91 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 16 (5,7,8) false (by decide +kernel))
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
  exact List.forall_mem_nil _

theorem geometryN0493 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0493) : False := by
  have p := q.lower
  have hbox := q.mixed_box hP hQ
  have hfloor := mixed_support_area p.anchors p.clearance (by decide)
    p.lowerP p.lowerQ hP hQ
  have hsums := q.diagonal_sums .mixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0493_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0493, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 9 1 6 7 (by decide) ⟨(sign_at_index hs 5 (0,9,6) true (by decide +kernel)), (sign_at_index hs 105 (9,1,6) true (by decide +kernel)), (sign_at_index hs 76 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (0,9,7) true (by decide +kernel)), (sign_at_index hs 109 (9,1,7) true (by decide +kernel)), (sign_at_index hs 82 (1,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 7 8 6 (by decide) ⟨(sign_at_index hs 45 (0,7,6) true (by decide +kernel)), (sign_at_index hs 24 (7,8,6) true (by decide +kernel)), (sign_at_index hs 19 (8,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 7 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 9 8 6 7 (by decide) ⟨(sign_at_index hs 5 (0,9,6) true (by decide +kernel)), (sign_at_index hs 26 (9,8,6) true (by decide +kernel)), (sign_at_index hs 19 (8,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (0,9,7) true (by decide +kernel)), (sign_at_index hs 25 (9,8,7) true (by decide +kernel)), (sign_at_index hs 9 (8,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 8 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 8) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 9 6 7 (by decide) ⟨(sign_at_index hs 1 (2,9,7) true (by decide +kernel)), (sign_at_index hs 23 (9,6,7) true (by decide +kernel)), (sign_at_index hs 46 (6,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 6) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 1 6 7 (by decide) ⟨(sign_at_index hs 96 (3,1,7) true (by decide +kernel)), (sign_at_index hs 48 (1,6,7) true (by decide +kernel)), (sign_at_index hs 47 (6,3,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 9 6 7 (by decide) ⟨(sign_at_index hs 110 (3,9,7) true (by decide +kernel)), (sign_at_index hs 23 (9,6,7) true (by decide +kernel)), (sign_at_index hs 47 (6,3,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 3) (V 6) (V 9)] at hf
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
        2 3 9 6 7 (by decide) ⟨(sign_at_index hs 78 (2,3,7) true (by decide +kernel)), (sign_at_index hs 110 (3,9,7) true (by decide +kernel)), (sign_at_index hs 23 (9,6,7) true (by decide +kernel)), (sign_at_index hs 46 (6,2,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 2 3 9 (by decide) (by decide) (by decide), eval_det_at .mixed 2 9 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 8 1 6 7 (by decide) ⟨(sign_at_index hs 108 (3,8,7) true (by decide +kernel)), (sign_at_index hs 107 (8,1,7) true (by decide +kernel)), (sign_at_index hs 48 (1,6,7) true (by decide +kernel)), (sign_at_index hs 47 (6,3,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 3 8 1 (by decide) (by decide) (by decide), eval_det_at .mixed 3 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_first 3 5 1 6 7 8 (by decide)
        ⟨(sign_at_index hs 69 (3,5,1) true (by decide +kernel)), (sign_at_index hs 75 (5,1,6) true (by decide +kernel)), (sign_at_index hs 95 (1,6,3) true (by decide +kernel)), (sign_at_index hs 40 (6,3,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 39 (3,5,7) true (by decide +kernel)), (sign_at_index hs 81 (5,1,7) true (by decide +kernel)), (sign_at_index hs 48 (1,6,7) true (by decide +kernel)), (sign_at_index hs 47 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 14 (3,5,8) true (by decide +kernel)), (sign_at_index hs 87 (5,1,8) true (by decide +kernel)), (sign_at_index hs 103 (1,6,8) true (by decide +kernel)), (sign_at_index hs 104 (6,3,8) true (by decide +kernel))⟩
        (mul_neg_of_neg_of_pos (sign_at_index hs 96 (1,3,7) false (by decide +kernel)) (sign_at_index hs 97 (1,3,8) true (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 50 (5,6,7) true (by decide +kernel)) (sign_at_index hs 22 (5,6,8) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 3) (V 7) (V 8) - sarea (V 1) (V 7) (V 8))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true, Bool.false_eq_true, ite_false]
      rw [eval_det_at .mixed 3 5 1 (by decide) (by decide) (by decide), eval_det_at .mixed 3 1 6 (by decide) (by decide) (by decide), eval_det_at .mixed 3 7 8 (by decide) (by decide) (by decide), eval_det_at .mixed 1 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 51 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 71 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 77 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 82 (0,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 45 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 19 (0,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 5 (0,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 0 (0,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 62 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 101 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 8 (by decide) (by decide) (by decide) false (sign_at_index hs 38 (2,1,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 10 (2,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 1 (2,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 91 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 96 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 1 8 (by decide) (by decide) (by decide) false (sign_at_index hs 97 (3,1,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 98 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 47 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 104 (3,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 106 (3,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 110 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 92 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 49 (4,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 87 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 32 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 48 (1,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 103 (1,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 107 (1,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 29 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 6 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 23 (6,7,9) true (by decide +kernel))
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

theorem geometryN0496 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0496) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0496_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0496, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 2 8 6 (by decide) ⟨(sign_at_index hs 71 (0,2,6) true (by decide +kernel)), (sign_at_index hs 20 (2,8,6) true (by decide +kernel)), (sign_at_index hs 19 (8,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 2 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 6 (by decide) ⟨(sign_at_index hs 2 (0,4,6) true (by decide +kernel)), (sign_at_index hs 36 (4,1,6) true (by decide +kernel)), (sign_at_index hs 76 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 4 8 6 9 (by decide) ⟨(sign_at_index hs 2 (0,4,6) true (by decide +kernel)), (sign_at_index hs 21 (4,8,6) true (by decide +kernel)), (sign_at_index hs 19 (8,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 1 (0,4,9) true (by decide +kernel)), (sign_at_index hs 31 (4,8,9) true (by decide +kernel)), (sign_at_index hs 28 (8,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 9 8 6 (by decide) ⟨(sign_at_index hs 5 (0,9,6) true (by decide +kernel)), (sign_at_index hs 26 (9,8,6) true (by decide +kernel)), (sign_at_index hs 19 (8,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 8 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 8) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 8 9 (by decide) ⟨(sign_at_index hs 91 (3,4,9) true (by decide +kernel)), (sign_at_index hs 31 (4,8,9) true (by decide +kernel)), (sign_at_index hs 30 (8,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 1 6 7 (by decide) ⟨(sign_at_index hs 96 (3,1,7) true (by decide +kernel)), (sign_at_index hs 48 (1,6,7) true (by decide +kernel)), (sign_at_index hs 47 (6,3,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 1 6 (by decide) (by decide) (by decide)]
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
        0 3 4 6 7 (by decide) ⟨(sign_at_index hs 100 (0,3,7) true (by decide +kernel)), (sign_at_index hs 79 (3,4,7) true (by decide +kernel)), (sign_at_index hs 49 (4,6,7) true (by decide +kernel)), (sign_at_index hs 45 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 3 4 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 3 9 6 7 (by decide) ⟨(sign_at_index hs 100 (0,3,7) true (by decide +kernel)), (sign_at_index hs 110 (3,9,7) true (by decide +kernel)), (sign_at_index hs 23 (9,6,7) true (by decide +kernel)), (sign_at_index hs 45 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 3 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 9 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 4 6 7 (by decide) ⟨(sign_at_index hs 78 (2,3,7) true (by decide +kernel)), (sign_at_index hs 79 (3,4,7) true (by decide +kernel)), (sign_at_index hs 49 (4,6,7) true (by decide +kernel)), (sign_at_index hs 46 (6,2,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 2 3 4 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 3 4 8 7 9 (by decide) ⟨(sign_at_index hs 61 (2,3,4) true (by decide +kernel)), (sign_at_index hs 85 (3,4,8) true (by decide +kernel)), (sign_at_index hs 17 (4,8,2) true (by decide +kernel)), (sign_at_index hs 84 (8,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 78 (2,3,7) true (by decide +kernel)), (sign_at_index hs 79 (3,4,7) true (by decide +kernel)), (sign_at_index hs 11 (4,8,7) true (by decide +kernel)), (sign_at_index hs 10 (8,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 90 (2,3,9) true (by decide +kernel)), (sign_at_index hs 91 (3,4,9) true (by decide +kernel)), (sign_at_index hs 31 (4,8,9) true (by decide +kernel)), (sign_at_index hs 27 (8,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 2 3 4 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 8 7 9 (by decide) ⟨(sign_at_index hs 91 (3,4,9) true (by decide +kernel)), (sign_at_index hs 31 (4,8,9) true (by decide +kernel)), (sign_at_index hs 25 (8,7,9) true (by decide +kernel)), (sign_at_index hs 110 (7,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 4 8 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 8 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 9 6 7 (by decide) ⟨(sign_at_index hs 79 (3,4,7) true (by decide +kernel)), (sign_at_index hs 3 (4,9,7) true (by decide +kernel)), (sign_at_index hs 23 (9,6,7) true (by decide +kernel)), (sign_at_index hs 47 (6,3,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 4 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 9 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_first 3 4 8 6 7 9 (by decide)
        ⟨(sign_at_index hs 85 (3,4,8) true (by decide +kernel)), (sign_at_index hs 21 (4,8,6) true (by decide +kernel)), (sign_at_index hs 104 (8,6,3) true (by decide +kernel)), (sign_at_index hs 73 (6,3,4) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 79 (3,4,7) true (by decide +kernel)), (sign_at_index hs 11 (4,8,7) true (by decide +kernel)), (sign_at_index hs 24 (8,6,7) true (by decide +kernel)), (sign_at_index hs 47 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 91 (3,4,9) true (by decide +kernel)), (sign_at_index hs 31 (4,8,9) true (by decide +kernel)), (sign_at_index hs 26 (8,6,9) true (by decide +kernel)), (sign_at_index hs 106 (6,3,9) true (by decide +kernel))⟩
        (mul_neg_of_neg_of_pos (sign_at_index hs 108 (8,3,7) false (by decide +kernel)) (sign_at_index hs 30 (8,3,9) true (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 49 (4,6,7) true (by decide +kernel)) (sign_at_index hs 7 (4,6,9) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 3) (V 7) (V 9) - sarea (V 8) (V 7) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true, Bool.false_eq_true, ite_false]
      rw [eval_det_at .weakMixed 3 4 8 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 8 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 7 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 8 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 51 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 71 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 59 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 4 6 (by decide) (by decide) (by decide) true (sign_at_index hs 2 (0,4,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 19 (0,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 5 (0,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 62 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 15 (2,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 101 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 67 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 91 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 108 (3,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 30 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 86 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 7 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 31 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 87 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 105 (1,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 29 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hfloor
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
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

end

end Heilbronn.Ten.SixBoundary.ExactHull
