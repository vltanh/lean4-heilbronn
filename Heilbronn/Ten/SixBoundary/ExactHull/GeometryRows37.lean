module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData07
public import Heilbronn.Ten.SixBoundary.ExactHull.Tables37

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

theorem geometryN0530 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0530) : False := by
  have p := q.lower
  have hbox := q.mixed_box hP hQ
  have hfloor := mixed_support_area p.anchors p.clearance (by decide)
    p.lowerP p.lowerQ hP hQ
  have hsums := q.diagonal_sums .mixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0530_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0530, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 5 1 6 8 (by decide) ⟨(sign_at_index hs 14 (0,5,6) true (by decide +kernel)), (sign_at_index hs 78 (5,1,6) true (by decide +kernel)), (sign_at_index hs 79 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 12 (0,5,8) true (by decide +kernel)), (sign_at_index hs 90 (5,1,8) true (by decide +kernel)), (sign_at_index hs 91 (1,0,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 6 7 9 (by decide) ⟨(sign_at_index hs 82 (3,4,7) true (by decide +kernel)), (sign_at_index hs 52 (4,6,7) true (by decide +kernel)), (sign_at_index hs 50 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 94 (3,4,9) true (by decide +kernel)), (sign_at_index hs 10 (4,6,9) true (by decide +kernel)), (sign_at_index hs 109 (6,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 1 6 7 (by decide) ⟨(sign_at_index hs 99 (3,1,7) true (by decide +kernel)), (sign_at_index hs 51 (1,6,7) true (by decide +kernel)), (sign_at_index hs 50 (6,3,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 48 (0,7,6) true (by decide +kernel)) (sign_at_index hs 51 (1,7,6) false (by decide +kernel))
      change _ ≤ (X 1).1-(X 0).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 8 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 22 (0,8,6) true (by decide +kernel)) (sign_at_index hs 106 (1,8,6) false (by decide +kernel))
      change _ ≤ (X 2).1-(X 0).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 9 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 8 (0,9,6) true (by decide +kernel)) (sign_at_index hs 108 (1,9,6) false (by decide +kernel))
      change _ ≤ (X 3).1-(X 0).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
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
  · exact boxFactor_nonneg hbox 9 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hmix.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 7 8 1 6 (by decide) ⟨(sign_at_index hs 48 (0,7,6) true (by decide +kernel)), (sign_at_index hs 27 (7,8,6) true (by decide +kernel)), (sign_at_index hs 106 (8,1,6) true (by decide +kernel)), (sign_at_index hs 79 (1,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 0 7 8 (by decide) (by decide) (by decide), eval_det_at .mixed 0 8 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 9 8 1 6 (by decide) ⟨(sign_at_index hs 8 (0,9,6) true (by decide +kernel)), (sign_at_index hs 29 (9,8,6) true (by decide +kernel)), (sign_at_index hs 106 (8,1,6) true (by decide +kernel)), (sign_at_index hs 79 (1,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 0 9 8 (by decide) (by decide) (by decide), eval_det_at .mixed 0 8 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 4 8 6 7 (by decide) ⟨(sign_at_index hs 2 (2,4,7) true (by decide +kernel)), (sign_at_index hs 5 (4,8,7) true (by decide +kernel)), (sign_at_index hs 27 (8,6,7) true (by decide +kernel)), (sign_at_index hs 49 (6,2,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 2 4 8 (by decide) (by decide) (by decide), eval_det_at .mixed 2 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 8 9 (by decide) ⟨(sign_at_index hs 94 (3,4,9) true (by decide +kernel)), (sign_at_index hs 95 (4,5,9) true (by decide +kernel)), (sign_at_index hs 35 (5,8,9) true (by decide +kernel)), (sign_at_index hs 33 (8,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 3 4 5 (by decide) (by decide) (by decide), eval_det_at .mixed 3 5 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 9 8 (by decide) ⟨(sign_at_index hs 89 (4,5,8) true (by decide +kernel)), (sign_at_index hs 90 (5,1,8) true (by decide +kernel)), (sign_at_index hs 32 (1,9,8) true (by decide +kernel)), (sign_at_index hs 34 (9,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 5 1 (by decide) (by decide) (by decide), eval_det_at .mixed 4 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_first 0 2 8 1 6 7 (by decide)
        ⟨(sign_at_index hs 86 (0,2,8) true (by decide +kernel)), (sign_at_index hs 41 (2,8,1) true (by decide +kernel)), (sign_at_index hs 91 (8,1,0) true (by decide +kernel)), (sign_at_index hs 57 (1,0,2) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 74 (0,2,6) true (by decide +kernel)), (sign_at_index hs 23 (2,8,6) true (by decide +kernel)), (sign_at_index hs 106 (8,1,6) true (by decide +kernel)), (sign_at_index hs 79 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 80 (0,2,7) true (by decide +kernel)), (sign_at_index hs 4 (2,8,7) true (by decide +kernel)), (sign_at_index hs 110 (8,1,7) true (by decide +kernel)), (sign_at_index hs 85 (1,0,7) true (by decide +kernel))⟩
        (mul_neg_of_neg_of_pos (sign_at_index hs 22 (8,0,6) false (by decide +kernel)) (sign_at_index hs 3 (8,0,7) true (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 104 (2,1,6) true (by decide +kernel)) (sign_at_index hs 105 (2,1,7) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 0) (V 6) (V 7) - sarea (V 8) (V 6) (V 7))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true, Bool.false_eq_true, ite_false]
      rw [eval_det_at .mixed 0 2 8 (by decide) (by decide) (by decide), eval_det_at .mixed 0 8 1 (by decide) (by decide) (by decide), eval_det_at .mixed 0 6 7 (by decide) (by decide) (by decide), eval_det_at .mixed 8 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 0 2 8 1 6 7 (by decide)
        ⟨(sign_at_index hs 86 (0,2,8) true (by decide +kernel)), (sign_at_index hs 41 (2,8,1) true (by decide +kernel)), (sign_at_index hs 91 (8,1,0) true (by decide +kernel)), (sign_at_index hs 57 (1,0,2) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 74 (0,2,6) true (by decide +kernel)), (sign_at_index hs 23 (2,8,6) true (by decide +kernel)), (sign_at_index hs 106 (8,1,6) true (by decide +kernel)), (sign_at_index hs 79 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 80 (0,2,7) true (by decide +kernel)), (sign_at_index hs 4 (2,8,7) true (by decide +kernel)), (sign_at_index hs 110 (8,1,7) true (by decide +kernel)), (sign_at_index hs 85 (1,0,7) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 104 (2,1,6) true (by decide +kernel)) (sign_at_index hs 105 (2,1,7) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 22 (0,8,6) true (by decide +kernel)) (sign_at_index hs 3 (0,8,7) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 2) (V 6) (V 7) - sarea (V 1) (V 6) (V 7))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .mixed 0 2 8 (by decide) (by decide) (by decide), eval_det_at .mixed 0 8 1 (by decide) (by decide) (by decide), eval_det_at .mixed 2 6 7 (by decide) (by decide) (by decide), eval_det_at .mixed 1 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 54 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 13 (0,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 79 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 48 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 22 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 65 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 5 7 (by decide) (by decide) (by decide) true (sign_at_index hs 1 (2,5,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 104 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 105 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 49 (2,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (2,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 0 (2,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 99 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 50 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 113 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 33 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 73 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 89 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 95 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 10 (4,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 34 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 90 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 25 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 35 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 32 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 6 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 27 (6,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 6 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 26 (6,7,9) true (by decide +kernel))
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

theorem geometryN0532 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0532) : False := by
  have p := q.lower
  have hbox := q.mixed_box hP hQ
  have hfloor := mixed_support_area p.anchors p.clearance (by decide)
    p.lowerP p.lowerQ hP hQ
  have hsums := q.diagonal_sums .mixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0532_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0532, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 2 1 6 (by decide) ⟨(sign_at_index hs 69 (0,2,6) true (by decide +kernel)), (sign_at_index hs 99 (2,1,6) true (by decide +kernel)), (sign_at_index hs 74 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 2 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 5 1 6 8 (by decide) ⟨(sign_at_index hs 9 (0,5,6) true (by decide +kernel)), (sign_at_index hs 73 (5,1,6) true (by decide +kernel)), (sign_at_index hs 74 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 7 (0,5,8) true (by decide +kernel)), (sign_at_index hs 85 (5,1,8) true (by decide +kernel)), (sign_at_index hs 86 (1,0,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 8 9 (by decide) ⟨(sign_at_index hs 89 (3,4,9) true (by decide +kernel)), (sign_at_index hs 29 (4,8,9) true (by decide +kernel)), (sign_at_index hs 28 (8,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 8 7 9 (by decide) ⟨(sign_at_index hs 29 (4,8,9) true (by decide +kernel)), (sign_at_index hs 23 (8,7,9) true (by decide +kernel)), (sign_at_index hs 0 (7,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 4 7 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 4) (V 7) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 1 9 8 (by decide) ⟨(sign_at_index hs 85 (5,1,8) true (by decide +kernel)), (sign_at_index hs 27 (1,9,8) true (by decide +kernel)), (sign_at_index hs 30 (9,5,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 5 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 43 (0,7,6) true (by decide +kernel)) (sign_at_index hs 46 (1,7,6) false (by decide +kernel))
      change _ ≤ (X 1).1-(X 0).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 8 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 17 (0,8,6) true (by decide +kernel)) (sign_at_index hs 101 (1,8,6) false (by decide +kernel))
      change _ ≤ (X 2).1-(X 0).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 9 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 3 (0,9,6) true (by decide +kernel)) (sign_at_index hs 103 (1,9,6) false (by decide +kernel))
      change _ ≤ (X 3).1-(X 0).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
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
      have hf := hmix.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        3 4 5 6 7 9 (by decide) ⟨(sign_at_index hs 65 (3,4,5) true (by decide +kernel)), (sign_at_index hs 72 (4,5,6) true (by decide +kernel)), (sign_at_index hs 38 (5,6,3) true (by decide +kernel)), (sign_at_index hs 71 (6,3,4) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 77 (3,4,7) true (by decide +kernel)), (sign_at_index hs 78 (4,5,7) true (by decide +kernel)), (sign_at_index hs 48 (5,6,7) true (by decide +kernel)), (sign_at_index hs 45 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 89 (3,4,9) true (by decide +kernel)), (sign_at_index hs 90 (4,5,9) true (by decide +kernel)), (sign_at_index hs 6 (5,6,9) true (by decide +kernel)), (sign_at_index hs 104 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 3 4 5 (by decide) (by decide) (by decide), eval_det_at .mixed 3 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 8 9 (by decide) ⟨(sign_at_index hs 89 (3,4,9) true (by decide +kernel)), (sign_at_index hs 90 (4,5,9) true (by decide +kernel)), (sign_at_index hs 30 (5,8,9) true (by decide +kernel)), (sign_at_index hs 28 (8,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 3 4 5 (by decide) (by decide) (by decide), eval_det_at .mixed 3 5 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        4 5 1 6 8 9 (by decide) ⟨(sign_at_index hs 68 (4,5,1) true (by decide +kernel)), (sign_at_index hs 73 (5,1,6) true (by decide +kernel)), (sign_at_index hs 34 (1,6,4) true (by decide +kernel)), (sign_at_index hs 72 (6,4,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 84 (4,5,8) true (by decide +kernel)), (sign_at_index hs 85 (5,1,8) true (by decide +kernel)), (sign_at_index hs 101 (1,6,8) true (by decide +kernel)), (sign_at_index hs 19 (6,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 90 (4,5,9) true (by decide +kernel)), (sign_at_index hs 91 (5,1,9) true (by decide +kernel)), (sign_at_index hs 103 (1,6,9) true (by decide +kernel)), (sign_at_index hs 5 (6,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 5 1 (by decide) (by decide) (by decide), eval_det_at .mixed 4 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        4 5 1 7 8 9 (by decide) ⟨(sign_at_index hs 68 (4,5,1) true (by decide +kernel)), (sign_at_index hs 79 (5,1,7) true (by decide +kernel)), (sign_at_index hs 33 (1,7,4) true (by decide +kernel)), (sign_at_index hs 78 (7,4,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 84 (4,5,8) true (by decide +kernel)), (sign_at_index hs 85 (5,1,8) true (by decide +kernel)), (sign_at_index hs 105 (1,7,8) true (by decide +kernel)), (sign_at_index hs 14 (7,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 90 (4,5,9) true (by decide +kernel)), (sign_at_index hs 91 (5,1,9) true (by decide +kernel)), (sign_at_index hs 107 (1,7,9) true (by decide +kernel)), (sign_at_index hs 0 (7,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 5 1 (by decide) (by decide) (by decide), eval_det_at .mixed 4 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 8 6 9 (by decide) ⟨(sign_at_index hs 90 (4,5,9) true (by decide +kernel)), (sign_at_index hs 30 (5,8,9) true (by decide +kernel)), (sign_at_index hs 24 (8,6,9) true (by decide +kernel)), (sign_at_index hs 5 (6,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 5 8 (by decide) (by decide) (by decide), eval_det_at .mixed 4 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 8 7 9 (by decide) ⟨(sign_at_index hs 90 (4,5,9) true (by decide +kernel)), (sign_at_index hs 30 (5,8,9) true (by decide +kernel)), (sign_at_index hs 23 (8,7,9) true (by decide +kernel)), (sign_at_index hs 0 (7,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 5 8 (by decide) (by decide) (by decide), eval_det_at .mixed 4 8 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_first 3 4 8 6 7 9 (by decide)
        ⟨(sign_at_index hs 83 (3,4,8) true (by decide +kernel)), (sign_at_index hs 19 (4,8,6) true (by decide +kernel)), (sign_at_index hs 102 (8,6,3) true (by decide +kernel)), (sign_at_index hs 71 (6,3,4) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 77 (3,4,7) true (by decide +kernel)), (sign_at_index hs 14 (4,8,7) true (by decide +kernel)), (sign_at_index hs 22 (8,6,7) true (by decide +kernel)), (sign_at_index hs 45 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 89 (3,4,9) true (by decide +kernel)), (sign_at_index hs 29 (4,8,9) true (by decide +kernel)), (sign_at_index hs 24 (8,6,9) true (by decide +kernel)), (sign_at_index hs 104 (6,3,9) true (by decide +kernel))⟩
        (mul_neg_of_neg_of_pos (sign_at_index hs 106 (8,3,7) false (by decide +kernel)) (sign_at_index hs 28 (8,3,9) true (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 47 (4,6,7) true (by decide +kernel)) (sign_at_index hs 5 (4,6,9) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 3) (V 7) (V 9) - sarea (V 8) (V 7) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true, Bool.false_eq_true, ite_false]
      rw [eval_det_at .mixed 3 4 8 (by decide) (by decide) (by decide), eval_det_at .mixed 3 8 6 (by decide) (by decide) (by decide), eval_det_at .mixed 3 7 9 (by decide) (by decide) (by decide), eval_det_at .mixed 8 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 3 4 8 6 7 9 (by decide)
        ⟨(sign_at_index hs 83 (3,4,8) true (by decide +kernel)), (sign_at_index hs 19 (4,8,6) true (by decide +kernel)), (sign_at_index hs 102 (8,6,3) true (by decide +kernel)), (sign_at_index hs 71 (6,3,4) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 77 (3,4,7) true (by decide +kernel)), (sign_at_index hs 14 (4,8,7) true (by decide +kernel)), (sign_at_index hs 22 (8,6,7) true (by decide +kernel)), (sign_at_index hs 45 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 89 (3,4,9) true (by decide +kernel)), (sign_at_index hs 29 (4,8,9) true (by decide +kernel)), (sign_at_index hs 24 (8,6,9) true (by decide +kernel)), (sign_at_index hs 104 (6,3,9) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 47 (4,6,7) true (by decide +kernel)) (sign_at_index hs 5 (4,6,9) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 106 (3,8,7) true (by decide +kernel)) (sign_at_index hs 28 (3,8,9) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 4) (V 7) (V 9) - sarea (V 6) (V 7) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .mixed 3 4 8 (by decide) (by decide) (by decide), eval_det_at .mixed 3 8 6 (by decide) (by decide) (by decide), eval_det_at .mixed 4 7 9 (by decide) (by decide) (by decide), eval_det_at .mixed 6 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 3 5 1 6 7 8 (by decide)
        ⟨(sign_at_index hs 67 (3,5,1) true (by decide +kernel)), (sign_at_index hs 73 (5,1,6) true (by decide +kernel)), (sign_at_index hs 93 (1,6,3) true (by decide +kernel)), (sign_at_index hs 38 (6,3,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 37 (3,5,7) true (by decide +kernel)), (sign_at_index hs 79 (5,1,7) true (by decide +kernel)), (sign_at_index hs 46 (1,6,7) true (by decide +kernel)), (sign_at_index hs 45 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 12 (3,5,8) true (by decide +kernel)), (sign_at_index hs 85 (5,1,8) true (by decide +kernel)), (sign_at_index hs 101 (1,6,8) true (by decide +kernel)), (sign_at_index hs 102 (6,3,8) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 48 (5,6,7) true (by decide +kernel)) (sign_at_index hs 20 (5,6,8) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 94 (3,1,7) true (by decide +kernel)) (sign_at_index hs 95 (3,1,8) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 5) (V 7) (V 8) - sarea (V 6) (V 7) (V 8))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .mixed 3 5 1 (by decide) (by decide) (by decide), eval_det_at .mixed 3 1 6 (by decide) (by decide) (by decide), eval_det_at .mixed 5 7 8 (by decide) (by decide) (by decide), eval_det_at .mixed 6 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 49 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 75 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 2 (0,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 74 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 43 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 17 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 26 (0,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 60 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 99 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 65 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 7 (by decide) (by decide) (by decide) true (sign_at_index hs 77 (3,4,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 89 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 94 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 45 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 106 (3,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 108 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 28 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 90 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 47 (4,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 5 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 0 (4,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 29 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 79 (5,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 85 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 20 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 6 (5,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 30 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 46 (1,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 27 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 6 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 21 (6,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 7 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 23 (7,8,9) false (by decide +kernel))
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

theorem geometryN0537 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0537) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0537_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0537, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 3 1 6 7 (by decide) ⟨(sign_at_index hs 94 (0,3,6) true (by decide +kernel)), (sign_at_index hs 90 (3,1,6) true (by decide +kernel)), (sign_at_index hs 71 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 95 (0,3,7) true (by decide +kernel)), (sign_at_index hs 91 (3,1,7) true (by decide +kernel)), (sign_at_index hs 77 (1,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 3 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 9 8 6 7 (by decide) ⟨(sign_at_index hs 17 (0,9,6) true (by decide +kernel)), (sign_at_index hs 21 (9,8,6) true (by decide +kernel)), (sign_at_index hs 6 (8,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 14 (0,9,7) true (by decide +kernel)), (sign_at_index hs 20 (9,8,7) true (by decide +kernel)), (sign_at_index hs 5 (8,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 8 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 8) (V 9)] at hf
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
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 2 3 8 6 7 (by decide) ⟨(sign_at_index hs 46 (0,2,3) true (by decide +kernel)), (sign_at_index hs 79 (2,3,8) true (by decide +kernel)), (sign_at_index hs 37 (3,8,0) true (by decide +kernel)), (sign_at_index hs 78 (8,0,2) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 66 (0,2,6) true (by decide +kernel)), (sign_at_index hs 67 (2,3,6) true (by decide +kernel)), (sign_at_index hs 99 (3,8,6) true (by decide +kernel)), (sign_at_index hs 6 (8,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 72 (0,2,7) true (by decide +kernel)), (sign_at_index hs 73 (2,3,7) true (by decide +kernel)), (sign_at_index hs 103 (3,8,7) true (by decide +kernel)), (sign_at_index hs 5 (8,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 3 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 3 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 7 1 6 (by decide) ⟨(sign_at_index hs 66 (0,2,6) true (by decide +kernel)), (sign_at_index hs 41 (2,7,6) true (by decide +kernel)), (sign_at_index hs 43 (7,1,6) true (by decide +kernel)), (sign_at_index hs 71 (1,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 7 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 7 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 7 8 1 6 (by decide) ⟨(sign_at_index hs 40 (0,7,6) true (by decide +kernel)), (sign_at_index hs 19 (7,8,6) true (by decide +kernel)), (sign_at_index hs 98 (8,1,6) true (by decide +kernel)), (sign_at_index hs 71 (1,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 7 8 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 8 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 46 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 66 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 72 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 9 (by decide) (by decide) (by decide) true (sign_at_index hs 84 (0,2,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 95 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 54 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 40 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 6 (0,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 5 (0,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 14 (0,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 9 (by decide) (by decide) (by decide) true (sign_at_index hs 85 (2,3,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 2 (2,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 96 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 97 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 86 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 1 (3,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 91 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 93 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 42 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 103 (3,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 105 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 25 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 65 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 7 (by decide) (by decide) (by decide) true (sign_at_index hs 75 (4,5,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 87 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 44 (4,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 12 (4,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 82 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 0 (5,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 24 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 6 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 18 (6,7,9) false (by decide +kernel))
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

theorem geometryN0539 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0539) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0539_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0539, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 6 (by decide) ⟨(sign_at_index hs 1 (0,4,6) true (by decide +kernel)), (sign_at_index hs 29 (4,1,6) true (by decide +kernel)), (sign_at_index hs 69 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 6 7 9 (by decide) ⟨(sign_at_index hs 72 (3,4,7) true (by decide +kernel)), (sign_at_index hs 42 (4,6,7) true (by decide +kernel)), (sign_at_index hs 40 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 84 (3,4,9) true (by decide +kernel)), (sign_at_index hs 14 (4,6,9) true (by decide +kernel)), (sign_at_index hs 99 (6,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 6 8 (by decide) ⟨(sign_at_index hs 79 (4,5,8) true (by decide +kernel)), (sign_at_index hs 7 (5,6,8) true (by decide +kernel)), (sign_at_index hs 6 (6,4,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 4 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        5 6 9 7 8 (by decide) ⟨(sign_at_index hs 43 (5,6,7) true (by decide +kernel)), (sign_at_index hs 16 (6,9,7) true (by decide +kernel)), (sign_at_index hs 9 (9,5,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 7 (5,6,8) true (by decide +kernel)), (sign_at_index hs 19 (6,9,8) true (by decide +kernel)), (sign_at_index hs 25 (9,5,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 5 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        6 9 8 7 (by decide) ⟨(sign_at_index hs 16 (6,9,7) true (by decide +kernel)), (sign_at_index hs 18 (9,8,7) true (by decide +kernel)), (sign_at_index hs 17 (8,6,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 6 8 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 6) (V 8) (V 9)] at hf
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
        0 2 7 1 6 (by decide) ⟨(sign_at_index hs 64 (0,2,6) true (by decide +kernel)), (sign_at_index hs 39 (2,7,6) true (by decide +kernel)), (sign_at_index hs 41 (7,1,6) true (by decide +kernel)), (sign_at_index hs 69 (1,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 7 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 7 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := three_quad_cost p 3 4 5 6 7 8 9 (by decide)
        ⟨(sign_at_index hs 60 (3,4,5) true (by decide +kernel)), (sign_at_index hs 67 (4,5,6) true (by decide +kernel)), (sign_at_index hs 33 (5,6,3) true (by decide +kernel)), (sign_at_index hs 66 (6,3,4) true (by decide +kernel))⟩ ⟨(sign_at_index hs 72 (3,4,7) true (by decide +kernel)), (sign_at_index hs 73 (4,5,7) true (by decide +kernel)), (sign_at_index hs 43 (5,6,7) true (by decide +kernel)), (sign_at_index hs 40 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 78 (3,4,8) true (by decide +kernel)), (sign_at_index hs 79 (4,5,8) true (by decide +kernel)), (sign_at_index hs 7 (5,6,8) true (by decide +kernel)), (sign_at_index hs 97 (6,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 84 (3,4,9) true (by decide +kernel)), (sign_at_index hs 85 (4,5,9) true (by decide +kernel)), (sign_at_index hs 13 (5,6,9) true (by decide +kernel)), (sign_at_index hs 99 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 4 5 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 5 6 (by decide) (by decide) (by decide)]
      norm_num [s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 9 8 6 7 (by decide) ⟨(sign_at_index hs 103 (3,9,7) true (by decide +kernel)), (sign_at_index hs 18 (9,8,7) true (by decide +kernel)), (sign_at_index hs 17 (8,6,7) true (by decide +kernel)), (sign_at_index hs 40 (6,3,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 9 8 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 6 8 (by decide) ⟨(sign_at_index hs 79 (4,5,8) true (by decide +kernel)), (sign_at_index hs 80 (5,1,8) true (by decide +kernel)), (sign_at_index hs 96 (1,6,8) true (by decide +kernel)), (sign_at_index hs 6 (6,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 4 5 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 4 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 9 8 (by decide) ⟨(sign_at_index hs 79 (4,5,8) true (by decide +kernel)), (sign_at_index hs 80 (5,1,8) true (by decide +kernel)), (sign_at_index hs 22 (1,9,8) true (by decide +kernel)), (sign_at_index hs 24 (9,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 4 5 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 4 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 44 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 4 6 (by decide) (by decide) (by decide) true (sign_at_index hs 1 (0,4,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 0 (0,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 69 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 38 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 21 (0,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 55 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 3 (2,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 94 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 84 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 91 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 103 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 23 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 42 (4,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 6 (4,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 10 (4,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 7 (5,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 25 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 100 (1,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 102 (1,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 6 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 16 (6,7,9) false (by decide +kernel))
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

theorem geometryN0540 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0540) : False := by
  have p := q.lower
  have hbox := q.mixed_box hP hQ
  have hfloor := mixed_support_area p.anchors p.clearance (by decide)
    p.lowerP p.lowerQ hP hQ
  have hsums := q.diagonal_sums .mixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0540_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0540, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 6 (by decide) ⟨(sign_at_index hs 3 (0,4,6) true (by decide +kernel)), (sign_at_index hs 34 (4,1,6) true (by decide +kernel)), (sign_at_index hs 74 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 5 1 6 8 (by decide) ⟨(sign_at_index hs 2 (0,5,6) true (by decide +kernel)), (sign_at_index hs 73 (5,1,6) true (by decide +kernel)), (sign_at_index hs 74 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (0,5,8) true (by decide +kernel)), (sign_at_index hs 85 (5,1,8) true (by decide +kernel)), (sign_at_index hs 86 (1,0,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 9 1 6 7 (by decide) ⟨(sign_at_index hs 20 (0,9,6) true (by decide +kernel)), (sign_at_index hs 103 (9,1,6) true (by decide +kernel)), (sign_at_index hs 74 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 17 (0,9,7) true (by decide +kernel)), (sign_at_index hs 107 (9,1,7) true (by decide +kernel)), (sign_at_index hs 80 (1,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 43 (0,7,6) true (by decide +kernel)) (sign_at_index hs 46 (1,7,6) false (by decide +kernel))
      change _ ≤ (X 1).1-(X 0).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 8 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 9 (0,8,6) true (by decide +kernel)) (sign_at_index hs 101 (1,8,6) false (by decide +kernel))
      change _ ≤ (X 2).1-(X 0).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 9 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 20 (0,9,6) true (by decide +kernel)) (sign_at_index hs 103 (1,9,6) false (by decide +kernel))
      change _ ≤ (X 3).1-(X 0).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 17 (0,9,7) true (by decide +kernel)) (sign_at_index hs 107 (1,9,7) false (by decide +kernel))
      change _ ≤ (X 3).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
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
        3 4 5 8 9 (by decide) ⟨(sign_at_index hs 89 (3,4,9) true (by decide +kernel)), (sign_at_index hs 90 (4,5,9) true (by decide +kernel)), (sign_at_index hs 30 (5,8,9) true (by decide +kernel)), (sign_at_index hs 28 (8,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 3 4 5 (by decide) (by decide) (by decide), eval_det_at .mixed 3 5 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 9 1 6 7 (by decide) ⟨(sign_at_index hs 108 (3,9,7) true (by decide +kernel)), (sign_at_index hs 107 (9,1,7) true (by decide +kernel)), (sign_at_index hs 46 (1,6,7) true (by decide +kernel)), (sign_at_index hs 45 (6,3,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 3 9 1 (by decide) (by decide) (by decide), eval_det_at .mixed 3 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 9 8 6 7 (by decide) ⟨(sign_at_index hs 108 (3,9,7) true (by decide +kernel)), (sign_at_index hs 23 (9,8,7) true (by decide +kernel)), (sign_at_index hs 22 (8,6,7) true (by decide +kernel)), (sign_at_index hs 45 (6,3,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 3 9 8 (by decide) (by decide) (by decide), eval_det_at .mixed 3 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 6 8 (by decide) ⟨(sign_at_index hs 84 (4,5,8) true (by decide +kernel)), (sign_at_index hs 85 (5,1,8) true (by decide +kernel)), (sign_at_index hs 101 (1,6,8) true (by decide +kernel)), (sign_at_index hs 11 (6,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 5 1 (by decide) (by decide) (by decide), eval_det_at .mixed 4 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 8 6 9 7 (by decide) ⟨(sign_at_index hs 7 (4,8,7) true (by decide +kernel)), (sign_at_index hs 22 (8,6,7) true (by decide +kernel)), (sign_at_index hs 21 (6,9,7) true (by decide +kernel)), (sign_at_index hs 15 (9,4,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 8 6 (by decide) (by decide) (by decide), eval_det_at .mixed 4 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        1 6 9 8 7 (by decide) ⟨(sign_at_index hs 46 (1,6,7) true (by decide +kernel)), (sign_at_index hs 21 (6,9,7) true (by decide +kernel)), (sign_at_index hs 23 (9,8,7) true (by decide +kernel)), (sign_at_index hs 105 (8,1,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 1 6 9 (by decide) (by decide) (by decide), eval_det_at .mixed 1 9 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_first 3 5 1 6 7 8 (by decide)
        ⟨(sign_at_index hs 67 (3,5,1) true (by decide +kernel)), (sign_at_index hs 73 (5,1,6) true (by decide +kernel)), (sign_at_index hs 93 (1,6,3) true (by decide +kernel)), (sign_at_index hs 38 (6,3,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 37 (3,5,7) true (by decide +kernel)), (sign_at_index hs 79 (5,1,7) true (by decide +kernel)), (sign_at_index hs 46 (1,6,7) true (by decide +kernel)), (sign_at_index hs 45 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 5 (3,5,8) true (by decide +kernel)), (sign_at_index hs 85 (5,1,8) true (by decide +kernel)), (sign_at_index hs 101 (1,6,8) true (by decide +kernel)), (sign_at_index hs 102 (6,3,8) true (by decide +kernel))⟩
        (mul_neg_of_neg_of_pos (sign_at_index hs 94 (1,3,7) false (by decide +kernel)) (sign_at_index hs 95 (1,3,8) true (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 48 (5,6,7) true (by decide +kernel)) (sign_at_index hs 12 (5,6,8) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 3) (V 7) (V 8) - sarea (V 1) (V 7) (V 8))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true, Bool.false_eq_true, ite_false]
      rw [eval_det_at .mixed 3 5 1 (by decide) (by decide) (by decide), eval_det_at .mixed 3 1 6 (by decide) (by decide) (by decide), eval_det_at .mixed 3 7 8 (by decide) (by decide) (by decide), eval_det_at .mixed 1 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 49 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 69 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 98 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 5 6 (by decide) (by decide) (by decide) true (sign_at_index hs 2 (0,5,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 0 (0,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 74 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 43 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 9 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 60 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 99 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 44 (2,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 25 (2,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 65 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 89 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 94 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 108 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 28 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 68 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 84 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 90 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 47 (4,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 11 (4,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 15 (4,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 29 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 12 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (5,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 105 (1,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 107 (1,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 27 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 6 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 22 (6,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 6 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 21 (6,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 7 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 23 (7,8,9) false (by decide +kernel))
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

theorem geometryN0542 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0542) : False := by
  have p := q.lower
  have hbox := q.mixed_box hP hQ
  have hfloor := mixed_support_area p.anchors p.clearance (by decide)
    p.lowerP p.lowerQ hP hQ
  have hsums := q.diagonal_sums .mixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0542_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0542, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 6 7 (by decide) ⟨(sign_at_index hs 66 (3,4,7) true (by decide +kernel)), (sign_at_index hs 36 (4,6,7) true (by decide +kernel)), (sign_at_index hs 34 (6,3,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        4 5 1 8 9 (by decide) ⟨(sign_at_index hs 73 (4,5,8) true (by decide +kernel)), (sign_at_index hs 74 (5,1,8) true (by decide +kernel)), (sign_at_index hs 12 (1,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 79 (4,5,9) true (by decide +kernel)), (sign_at_index hs 80 (5,1,9) true (by decide +kernel)), (sign_at_index hs 8 (1,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 4 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 32 (0,7,6) true (by decide +kernel)) (sign_at_index hs 35 (1,7,6) false (by decide +kernel))
      change _ ≤ (X 1).1-(X 0).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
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
  · exact boxFactor_nonneg hbox 4 (by decide)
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
      have hf := hmix.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hmix.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 4 6 7 (by decide) ⟨(sign_at_index hs 65 (2,3,7) true (by decide +kernel)), (sign_at_index hs 66 (3,4,7) true (by decide +kernel)), (sign_at_index hs 36 (4,6,7) true (by decide +kernel)), (sign_at_index hs 33 (6,2,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 2 3 4 (by decide) (by decide) (by decide), eval_det_at .mixed 2 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 38 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 58 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 63 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 32 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 65 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 88 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 7 (by decide) (by decide) (by decide) true (sign_at_index hs 66 (3,4,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 83 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 34 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 36 (4,6,7) true (by decide +kernel))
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
      have hf := hsums.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

end

end Heilbronn.Ten.SixBoundary.ExactHull
