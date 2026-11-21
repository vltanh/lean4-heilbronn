module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData01
public import Heilbronn.Ten.SixBoundary.ExactHull.Tables15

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

theorem geometryN0236 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0236) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0236_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0236, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 5 1 7 8 (by decide) ⟨(sign_at_index hs 3 (0,5,7) true (by decide +kernel)), (sign_at_index hs 87 (5,1,7) true (by decide +kernel)), (sign_at_index hs 88 (1,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 1 (0,5,8) true (by decide +kernel)), (sign_at_index hs 93 (5,1,8) true (by decide +kernel)), (sign_at_index hs 94 (1,0,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 6 (by decide) ⟨(sign_at_index hs 78 (2,3,6) true (by decide +kernel)), (sign_at_index hs 48 (3,5,6) true (by decide +kernel)), (sign_at_index hs 21 (5,2,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 8 1 7 (by decide) ⟨(sign_at_index hs 11 (2,8,7) true (by decide +kernel)), (sign_at_index hs 113 (8,1,7) true (by decide +kernel)), (sign_at_index hs 108 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 8 9 (by decide) ⟨(sign_at_index hs 97 (3,4,9) true (by decide +kernel)), (sign_at_index hs 39 (4,8,9) true (by decide +kernel)), (sign_at_index hs 38 (8,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 6 9 (by decide) ⟨(sign_at_index hs 98 (4,5,9) true (by decide +kernel)), (sign_at_index hs 27 (5,6,9) true (by decide +kernel)), (sign_at_index hs 26 (6,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 1 6 8 (by decide) ⟨(sign_at_index hs 93 (5,1,8) true (by decide +kernel)), (sign_at_index hs 109 (1,6,8) true (by decide +kernel)), (sign_at_index hs 32 (6,5,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 6 (by decide) (by decide) (by decide)]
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
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 4 6 (by decide) ⟨(sign_at_index hs 77 (0,2,6) true (by decide +kernel)), (sign_at_index hs 78 (2,3,6) true (by decide +kernel)), (sign_at_index hs 79 (3,4,6) true (by decide +kernel)), (sign_at_index hs 5 (4,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 4 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 9 6 (by decide) ⟨(sign_at_index hs 77 (0,2,6) true (by decide +kernel)), (sign_at_index hs 78 (2,3,6) true (by decide +kernel)), (sign_at_index hs 112 (3,9,6) true (by decide +kernel)), (sign_at_index hs 24 (9,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 6 1 7 (by decide) ⟨(sign_at_index hs 83 (0,2,7) true (by decide +kernel)), (sign_at_index hs 52 (2,6,7) true (by decide +kernel)), (sign_at_index hs 54 (6,1,7) true (by decide +kernel)), (sign_at_index hs 88 (1,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 6 (by decide) (by decide) (by decide), eval_det_at .central 0 6 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 6 9 (by decide) ⟨(sign_at_index hs 97 (3,4,9) true (by decide +kernel)), (sign_at_index hs 98 (4,5,9) true (by decide +kernel)), (sign_at_index hs 27 (5,6,9) true (by decide +kernel)), (sign_at_index hs 112 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 8 9 (by decide) ⟨(sign_at_index hs 97 (3,4,9) true (by decide +kernel)), (sign_at_index hs 98 (4,5,9) true (by decide +kernel)), (sign_at_index hs 40 (5,8,9) true (by decide +kernel)), (sign_at_index hs 38 (8,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 8 6 9 (by decide) ⟨(sign_at_index hs 97 (3,4,9) true (by decide +kernel)), (sign_at_index hs 39 (4,8,9) true (by decide +kernel)), (sign_at_index hs 34 (8,6,9) true (by decide +kernel)), (sign_at_index hs 112 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 8 (by decide) (by decide) (by decide), eval_det_at .central 3 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 5 1 7 8 (by decide) ⟨(sign_at_index hs 28 (3,5,8) true (by decide +kernel)), (sign_at_index hs 93 (5,1,8) true (by decide +kernel)), (sign_at_index hs 113 (1,7,8) true (by decide +kernel)), (sign_at_index hs 114 (7,3,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 5 1 (by decide) (by decide) (by decide), eval_det_at .central 3 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        4 5 1 6 8 9 (by decide) ⟨(sign_at_index hs 76 (4,5,1) true (by decide +kernel)), (sign_at_index hs 81 (5,1,6) true (by decide +kernel)), (sign_at_index hs 44 (1,6,4) true (by decide +kernel)), (sign_at_index hs 80 (6,4,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 92 (4,5,8) true (by decide +kernel)), (sign_at_index hs 93 (5,1,8) true (by decide +kernel)), (sign_at_index hs 109 (1,6,8) true (by decide +kernel)), (sign_at_index hs 31 (6,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 98 (4,5,9) true (by decide +kernel)), (sign_at_index hs 99 (5,1,9) true (by decide +kernel)), (sign_at_index hs 111 (1,6,9) true (by decide +kernel)), (sign_at_index hs 26 (6,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 1 (by decide) (by decide) (by decide), eval_det_at .central 4 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 9 8 (by decide) ⟨(sign_at_index hs 92 (4,5,8) true (by decide +kernel)), (sign_at_index hs 93 (5,1,8) true (by decide +kernel)), (sign_at_index hs 37 (1,9,8) true (by decide +kernel)), (sign_at_index hs 39 (9,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 1 (by decide) (by decide) (by decide), eval_det_at .central 4 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 8 6 9 (by decide) ⟨(sign_at_index hs 98 (4,5,9) true (by decide +kernel)), (sign_at_index hs 40 (5,8,9) true (by decide +kernel)), (sign_at_index hs 34 (8,6,9) true (by decide +kernel)), (sign_at_index hs 26 (6,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 8 (by decide) (by decide) (by decide), eval_det_at .central 4 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 1 7 9 8 (by decide) ⟨(sign_at_index hs 93 (5,1,8) true (by decide +kernel)), (sign_at_index hs 113 (1,7,8) true (by decide +kernel)), (sign_at_index hs 33 (7,9,8) true (by decide +kernel)), (sign_at_index hs 40 (9,5,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide), eval_det_at .central 5 7 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 7 6 9 8 (by decide) ⟨(sign_at_index hs 13 (5,7,8) true (by decide +kernel)), (sign_at_index hs 42 (7,6,8) true (by decide +kernel)), (sign_at_index hs 34 (6,9,8) true (by decide +kernel)), (sign_at_index hs 40 (9,5,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 5 7 6 (by decide) (by decide) (by decide), eval_det_at .central 5 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 2 3 5 1 6 8 (by decide)
        ⟨(sign_at_index hs 68 (2,3,5) true (by decide +kernel)), (sign_at_index hs 75 (3,5,1) true (by decide +kernel)), (sign_at_index hs 72 (5,1,2) true (by decide +kernel)), (sign_at_index hs 69 (1,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 78 (2,3,6) true (by decide +kernel)), (sign_at_index hs 48 (3,5,6) true (by decide +kernel)), (sign_at_index hs 81 (5,1,6) true (by decide +kernel)), (sign_at_index hs 107 (1,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 90 (2,3,8) true (by decide +kernel)), (sign_at_index hs 28 (3,5,8) true (by decide +kernel)), (sign_at_index hs 93 (5,1,8) true (by decide +kernel)), (sign_at_index hs 46 (1,2,8) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 101 (3,1,6) true (by decide +kernel)) (sign_at_index hs 103 (3,1,8) false (by decide +kernel))) (mul_neg_of_neg_of_pos (sign_at_index hs 21 (2,5,6) false (by decide +kernel)) (sign_at_index hs 0 (2,5,8) true (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 3) (V 6) (V 8) - sarea (V 1) (V 6) (V 8))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide), eval_det_at .central 2 5 1 (by decide) (by decide) (by decide), eval_det_at .central 3 6 8 (by decide) (by decide) (by decide), eval_det_at .central 1 6 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 4 5 7 6 8 9 (by decide)
        ⟨(sign_at_index hs 86 (4,5,7) true (by decide +kernel)), (sign_at_index hs 56 (5,7,6) true (by decide +kernel)), (sign_at_index hs 55 (7,6,4) true (by decide +kernel)), (sign_at_index hs 80 (6,4,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 92 (4,5,8) true (by decide +kernel)), (sign_at_index hs 13 (5,7,8) true (by decide +kernel)), (sign_at_index hs 42 (7,6,8) true (by decide +kernel)), (sign_at_index hs 31 (6,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 98 (4,5,9) true (by decide +kernel)), (sign_at_index hs 18 (5,7,9) true (by decide +kernel)), (sign_at_index hs 41 (7,6,9) true (by decide +kernel)), (sign_at_index hs 26 (6,4,9) true (by decide +kernel))⟩
        (mul_neg_of_neg_of_pos (sign_at_index hs 32 (5,6,8) false (by decide +kernel)) (sign_at_index hs 27 (5,6,9) true (by decide +kernel))) (mul_neg_of_neg_of_pos (sign_at_index hs 12 (4,7,8) false (by decide +kernel)) (sign_at_index hs 17 (4,7,9) true (by decide +kernel)))
      have hg := le_abs_self (sarea (V 5) (V 8) (V 9) - sarea (V 6) (V 8) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true, Bool.false_eq_true, ite_false]
      rw [eval_det_at .central 4 5 7 (by decide) (by decide) (by decide), eval_det_at .central 4 7 6 (by decide) (by decide) (by decide), eval_det_at .central 5 8 9 (by decide) (by decide) (by decide), eval_det_at .central 6 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 57 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 77 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 83 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 105 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 65 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 1 (0,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 51 (0,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 24 (0,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 10 (0,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 68 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 4 6 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (2,4,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 4 7 (by decide) (by decide) (by decide) true (sign_at_index hs 8 (2,4,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 108 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 25 (2,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 73 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 6 (by decide) (by decide) (by decide) true (sign_at_index hs 79 (3,4,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 97 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 102 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 53 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 112 (3,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 38 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 76 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 98 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 1 9 (by decide) (by decide) (by decide) true (sign_at_index hs 14 (4,1,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 26 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 12 (4,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 17 (4,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 39 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 93 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 32 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 27 (5,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 13 (5,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 40 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 54 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 113 (1,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 37 (1,8,9) false (by decide +kernel))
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

theorem geometryN0238 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0238) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', hprod⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0238_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0238, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 2 5 8 (by decide) ⟨(sign_at_index hs 89 (0,2,8) true (by decide +kernel)), (sign_at_index hs 0 (2,5,8) true (by decide +kernel)), (sign_at_index hs 1 (5,0,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 2 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 6 (by decide) ⟨(sign_at_index hs 78 (2,3,6) true (by decide +kernel)), (sign_at_index hs 48 (3,5,6) true (by decide +kernel)), (sign_at_index hs 21 (5,2,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 3 1 6 7 (by decide) ⟨(sign_at_index hs 78 (2,3,6) true (by decide +kernel)), (sign_at_index hs 101 (3,1,6) true (by decide +kernel)), (sign_at_index hs 107 (1,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 84 (2,3,7) true (by decide +kernel)), (sign_at_index hs 102 (3,1,7) true (by decide +kernel)), (sign_at_index hs 108 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 9 6 (by decide) ⟨(sign_at_index hs 78 (2,3,6) true (by decide +kernel)), (sign_at_index hs 112 (3,9,6) true (by decide +kernel)), (sign_at_index hs 25 (9,2,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 5 1 7 8 (by decide) ⟨(sign_at_index hs 2 (2,5,7) true (by decide +kernel)), (sign_at_index hs 87 (5,1,7) true (by decide +kernel)), (sign_at_index hs 108 (1,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (2,5,8) true (by decide +kernel)), (sign_at_index hs 93 (5,1,8) true (by decide +kernel)), (sign_at_index hs 46 (1,2,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 6 1 7 (by decide) ⟨(sign_at_index hs 52 (2,6,7) true (by decide +kernel)), (sign_at_index hs 54 (6,1,7) true (by decide +kernel)), (sign_at_index hs 108 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 6)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 8 9 (by decide) ⟨(sign_at_index hs 97 (3,4,9) true (by decide +kernel)), (sign_at_index hs 39 (4,8,9) true (by decide +kernel)), (sign_at_index hs 38 (8,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 8 (by decide) (by decide) (by decide)]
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
      have hf := hprod
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 9 6 (by decide) ⟨(sign_at_index hs 77 (0,2,6) true (by decide +kernel)), (sign_at_index hs 78 (2,3,6) true (by decide +kernel)), (sign_at_index hs 112 (3,9,6) true (by decide +kernel)), (sign_at_index hs 24 (9,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 6 1 7 (by decide) ⟨(sign_at_index hs 83 (0,2,7) true (by decide +kernel)), (sign_at_index hs 52 (2,6,7) true (by decide +kernel)), (sign_at_index hs 54 (6,1,7) true (by decide +kernel)), (sign_at_index hs 88 (1,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 6 (by decide) (by decide) (by decide), eval_det_at .central 0 6 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 3 9 1 6 7 (by decide) ⟨(sign_at_index hs 49 (0,3,9) true (by decide +kernel)), (sign_at_index hs 104 (3,9,1) true (by decide +kernel)), (sign_at_index hs 100 (9,1,0) true (by decide +kernel)), (sign_at_index hs 63 (1,0,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 105 (0,3,6) true (by decide +kernel)), (sign_at_index hs 112 (3,9,6) true (by decide +kernel)), (sign_at_index hs 111 (9,1,6) true (by decide +kernel)), (sign_at_index hs 82 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 106 (0,3,7) true (by decide +kernel)), (sign_at_index hs 116 (3,9,7) true (by decide +kernel)), (sign_at_index hs 115 (9,1,7) true (by decide +kernel)), (sign_at_index hs 88 (1,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 3 9 (by decide) (by decide) (by decide), eval_det_at .central 0 9 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 3 4 8 6 9 (by decide) ⟨(sign_at_index hs 67 (2,3,4) true (by decide +kernel)), (sign_at_index hs 91 (3,4,8) true (by decide +kernel)), (sign_at_index hs 6 (4,8,2) true (by decide +kernel)), (sign_at_index hs 90 (8,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 78 (2,3,6) true (by decide +kernel)), (sign_at_index hs 79 (3,4,6) true (by decide +kernel)), (sign_at_index hs 31 (4,8,6) true (by decide +kernel)), (sign_at_index hs 30 (8,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 96 (2,3,9) true (by decide +kernel)), (sign_at_index hs 97 (3,4,9) true (by decide +kernel)), (sign_at_index hs 39 (4,8,9) true (by decide +kernel)), (sign_at_index hs 35 (8,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 3 4 (by decide) (by decide) (by decide), eval_det_at .central 2 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 6 9 (by decide) ⟨(sign_at_index hs 97 (3,4,9) true (by decide +kernel)), (sign_at_index hs 98 (4,5,9) true (by decide +kernel)), (sign_at_index hs 27 (5,6,9) true (by decide +kernel)), (sign_at_index hs 112 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 8 9 (by decide) ⟨(sign_at_index hs 97 (3,4,9) true (by decide +kernel)), (sign_at_index hs 98 (4,5,9) true (by decide +kernel)), (sign_at_index hs 40 (5,8,9) true (by decide +kernel)), (sign_at_index hs 38 (8,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 8 6 9 (by decide) ⟨(sign_at_index hs 97 (3,4,9) true (by decide +kernel)), (sign_at_index hs 39 (4,8,9) true (by decide +kernel)), (sign_at_index hs 34 (8,6,9) true (by decide +kernel)), (sign_at_index hs 112 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 8 (by decide) (by decide) (by decide), eval_det_at .central 3 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 8 6 9 (by decide) ⟨(sign_at_index hs 98 (4,5,9) true (by decide +kernel)), (sign_at_index hs 40 (5,8,9) true (by decide +kernel)), (sign_at_index hs 34 (8,6,9) true (by decide +kernel)), (sign_at_index hs 26 (6,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 8 (by decide) (by decide) (by decide), eval_det_at .central 4 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 57 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 77 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 8 (by decide) (by decide) (by decide) true (sign_at_index hs 89 (0,2,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 105 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 5 8 (by decide) (by decide) (by decide) false (sign_at_index hs 1 (0,5,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 36 (0,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 4 6 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (2,4,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 0 (2,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 25 (2,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 73 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 6 (by decide) (by decide) (by decide) true (sign_at_index hs 79 (3,4,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 97 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 112 (3,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 38 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 92 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 26 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 39 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 32 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 27 (5,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 40 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 37 (1,8,9) false (by decide +kernel))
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

theorem geometryN0239 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0239) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0239_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0239, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 7 (by decide) ⟨(sign_at_index hs 9 (0,4,7) true (by decide +kernel)), (sign_at_index hs 43 (4,1,7) true (by decide +kernel)), (sign_at_index hs 88 (1,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 3 5 6 8 (by decide) ⟨(sign_at_index hs 78 (2,3,6) true (by decide +kernel)), (sign_at_index hs 48 (3,5,6) true (by decide +kernel)), (sign_at_index hs 21 (5,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 90 (2,3,8) true (by decide +kernel)), (sign_at_index hs 28 (3,5,8) true (by decide +kernel)), (sign_at_index hs 0 (5,2,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 8 9 (by decide) ⟨(sign_at_index hs 97 (3,4,9) true (by decide +kernel)), (sign_at_index hs 39 (4,8,9) true (by decide +kernel)), (sign_at_index hs 38 (8,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 8 6 9 (by decide) ⟨(sign_at_index hs 39 (4,8,9) true (by decide +kernel)), (sign_at_index hs 34 (8,6,9) true (by decide +kernel)), (sign_at_index hs 26 (6,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 4) (V 6) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 1 9 8 (by decide) ⟨(sign_at_index hs 93 (5,1,8) true (by decide +kernel)), (sign_at_index hs 37 (1,9,8) true (by decide +kernel)), (sign_at_index hs 40 (9,5,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 9 (by decide) (by decide) (by decide)]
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
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 7 6 (by decide) ⟨(sign_at_index hs 77 (0,2,6) true (by decide +kernel)), (sign_at_index hs 78 (2,3,6) true (by decide +kernel)), (sign_at_index hs 53 (3,7,6) true (by decide +kernel)), (sign_at_index hs 51 (7,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 9 6 (by decide) ⟨(sign_at_index hs 77 (0,2,6) true (by decide +kernel)), (sign_at_index hs 78 (2,3,6) true (by decide +kernel)), (sign_at_index hs 112 (3,9,6) true (by decide +kernel)), (sign_at_index hs 24 (9,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 3 4 7 6 9 (by decide) ⟨(sign_at_index hs 61 (0,3,4) true (by decide +kernel)), (sign_at_index hs 85 (3,4,7) true (by decide +kernel)), (sign_at_index hs 9 (4,7,0) true (by decide +kernel)), (sign_at_index hs 106 (7,0,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 105 (0,3,6) true (by decide +kernel)), (sign_at_index hs 79 (3,4,6) true (by decide +kernel)), (sign_at_index hs 55 (4,7,6) true (by decide +kernel)), (sign_at_index hs 51 (7,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 49 (0,3,9) true (by decide +kernel)), (sign_at_index hs 97 (3,4,9) true (by decide +kernel)), (sign_at_index hs 17 (4,7,9) true (by decide +kernel)), (sign_at_index hs 15 (7,0,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 3 4 (by decide) (by decide) (by decide), eval_det_at .central 0 4 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 8 5 1 7 (by decide) ⟨(sign_at_index hs 10 (0,8,7) true (by decide +kernel)), (sign_at_index hs 13 (8,5,7) true (by decide +kernel)), (sign_at_index hs 87 (5,1,7) true (by decide +kernel)), (sign_at_index hs 88 (1,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 8 5 (by decide) (by decide) (by decide), eval_det_at .central 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 3 4 8 6 9 (by decide) ⟨(sign_at_index hs 67 (2,3,4) true (by decide +kernel)), (sign_at_index hs 91 (3,4,8) true (by decide +kernel)), (sign_at_index hs 6 (4,8,2) true (by decide +kernel)), (sign_at_index hs 90 (8,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 78 (2,3,6) true (by decide +kernel)), (sign_at_index hs 79 (3,4,6) true (by decide +kernel)), (sign_at_index hs 31 (4,8,6) true (by decide +kernel)), (sign_at_index hs 30 (8,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 96 (2,3,9) true (by decide +kernel)), (sign_at_index hs 97 (3,4,9) true (by decide +kernel)), (sign_at_index hs 39 (4,8,9) true (by decide +kernel)), (sign_at_index hs 35 (8,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 3 4 (by decide) (by decide) (by decide), eval_det_at .central 2 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 8 9 (by decide) ⟨(sign_at_index hs 97 (3,4,9) true (by decide +kernel)), (sign_at_index hs 98 (4,5,9) true (by decide +kernel)), (sign_at_index hs 40 (5,8,9) true (by decide +kernel)), (sign_at_index hs 38 (8,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 7 6 9 (by decide) ⟨(sign_at_index hs 97 (3,4,9) true (by decide +kernel)), (sign_at_index hs 17 (4,7,9) true (by decide +kernel)), (sign_at_index hs 41 (7,6,9) true (by decide +kernel)), (sign_at_index hs 112 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 7 (by decide) (by decide) (by decide), eval_det_at .central 3 7 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 8 6 9 (by decide) ⟨(sign_at_index hs 97 (3,4,9) true (by decide +kernel)), (sign_at_index hs 39 (4,8,9) true (by decide +kernel)), (sign_at_index hs 34 (8,6,9) true (by decide +kernel)), (sign_at_index hs 112 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 8 (by decide) (by decide) (by decide), eval_det_at .central 3 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 5 1 7 8 (by decide) ⟨(sign_at_index hs 28 (3,5,8) true (by decide +kernel)), (sign_at_index hs 93 (5,1,8) true (by decide +kernel)), (sign_at_index hs 113 (1,7,8) true (by decide +kernel)), (sign_at_index hs 114 (7,3,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 5 1 (by decide) (by decide) (by decide), eval_det_at .central 3 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 7 8 (by decide) ⟨(sign_at_index hs 92 (4,5,8) true (by decide +kernel)), (sign_at_index hs 93 (5,1,8) true (by decide +kernel)), (sign_at_index hs 113 (1,7,8) true (by decide +kernel)), (sign_at_index hs 12 (7,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 1 (by decide) (by decide) (by decide), eval_det_at .central 4 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 8 6 9 (by decide) ⟨(sign_at_index hs 98 (4,5,9) true (by decide +kernel)), (sign_at_index hs 40 (5,8,9) true (by decide +kernel)), (sign_at_index hs 34 (8,6,9) true (by decide +kernel)), (sign_at_index hs 26 (6,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 8 (by decide) (by decide) (by decide), eval_det_at .central 4 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 1 7 6 8 (by decide) ⟨(sign_at_index hs 93 (5,1,8) true (by decide +kernel)), (sign_at_index hs 113 (1,7,8) true (by decide +kernel)), (sign_at_index hs 42 (7,6,8) true (by decide +kernel)), (sign_at_index hs 32 (6,5,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide), eval_det_at .central 5 7 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 1 7 9 8 (by decide) ⟨(sign_at_index hs 93 (5,1,8) true (by decide +kernel)), (sign_at_index hs 113 (1,7,8) true (by decide +kernel)), (sign_at_index hs 33 (7,9,8) true (by decide +kernel)), (sign_at_index hs 40 (9,5,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide), eval_det_at .central 5 7 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := q.upper_area_bound
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_first 2 9 5 1 7 8 (by decide)
        ⟨(sign_at_index hs 19 (2,9,5) true (by decide +kernel)), (sign_at_index hs 99 (9,5,1) true (by decide +kernel)), (sign_at_index hs 72 (5,1,2) true (by decide +kernel)), (sign_at_index hs 45 (1,2,9) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 16 (2,9,7) true (by decide +kernel)), (sign_at_index hs 18 (9,5,7) true (by decide +kernel)), (sign_at_index hs 87 (5,1,7) true (by decide +kernel)), (sign_at_index hs 108 (1,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 35 (2,9,8) true (by decide +kernel)), (sign_at_index hs 40 (9,5,8) true (by decide +kernel)), (sign_at_index hs 93 (5,1,8) true (by decide +kernel)), (sign_at_index hs 46 (1,2,8) true (by decide +kernel))⟩
        (mul_neg_of_neg_of_pos (sign_at_index hs 2 (5,2,7) false (by decide +kernel)) (sign_at_index hs 0 (5,2,8) true (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 115 (9,1,7) true (by decide +kernel)) (sign_at_index hs 37 (9,1,8) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 2) (V 7) (V 8) - sarea (V 5) (V 7) (V 8))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true, Bool.false_eq_true, ite_false]
      rw [eval_det_at .central 2 9 5 (by decide) (by decide) (by decide), eval_det_at .central 2 5 1 (by decide) (by decide) (by decide), eval_det_at .central 2 7 8 (by decide) (by decide) (by decide), eval_det_at .central 5 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_first 4 5 7 6 8 9 (by decide)
        ⟨(sign_at_index hs 86 (4,5,7) true (by decide +kernel)), (sign_at_index hs 56 (5,7,6) true (by decide +kernel)), (sign_at_index hs 55 (7,6,4) true (by decide +kernel)), (sign_at_index hs 80 (6,4,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 92 (4,5,8) true (by decide +kernel)), (sign_at_index hs 13 (5,7,8) true (by decide +kernel)), (sign_at_index hs 42 (7,6,8) true (by decide +kernel)), (sign_at_index hs 31 (6,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 98 (4,5,9) true (by decide +kernel)), (sign_at_index hs 18 (5,7,9) true (by decide +kernel)), (sign_at_index hs 41 (7,6,9) true (by decide +kernel)), (sign_at_index hs 26 (6,4,9) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 12 (7,4,8) true (by decide +kernel)) (sign_at_index hs 17 (7,4,9) false (by decide +kernel))) (mul_neg_of_neg_of_pos (sign_at_index hs 32 (5,6,8) false (by decide +kernel)) (sign_at_index hs 27 (5,6,9) true (by decide +kernel)))
      have hg := le_abs_self (sarea (V 4) (V 8) (V 9) - sarea (V 7) (V 8) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, Bool.false_eq_true, ite_false]
      rw [eval_det_at .central 4 5 7 (by decide) (by decide) (by decide), eval_det_at .central 4 7 6 (by decide) (by decide) (by decide), eval_det_at .central 4 8 9 (by decide) (by decide) (by decide), eval_det_at .central 7 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 4 5 7 6 8 9 (by decide)
        ⟨(sign_at_index hs 86 (4,5,7) true (by decide +kernel)), (sign_at_index hs 56 (5,7,6) true (by decide +kernel)), (sign_at_index hs 55 (7,6,4) true (by decide +kernel)), (sign_at_index hs 80 (6,4,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 92 (4,5,8) true (by decide +kernel)), (sign_at_index hs 13 (5,7,8) true (by decide +kernel)), (sign_at_index hs 42 (7,6,8) true (by decide +kernel)), (sign_at_index hs 31 (6,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 98 (4,5,9) true (by decide +kernel)), (sign_at_index hs 18 (5,7,9) true (by decide +kernel)), (sign_at_index hs 41 (7,6,9) true (by decide +kernel)), (sign_at_index hs 26 (6,4,9) true (by decide +kernel))⟩
        (mul_neg_of_neg_of_pos (sign_at_index hs 32 (5,6,8) false (by decide +kernel)) (sign_at_index hs 27 (5,6,9) true (by decide +kernel))) (mul_neg_of_neg_of_pos (sign_at_index hs 12 (4,7,8) false (by decide +kernel)) (sign_at_index hs 17 (4,7,9) true (by decide +kernel)))
      have hg := le_abs_self (sarea (V 5) (V 8) (V 9) - sarea (V 6) (V 8) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true, Bool.false_eq_true, ite_false]
      rw [eval_det_at .central 4 5 7 (by decide) (by decide) (by decide), eval_det_at .central 4 7 6 (by decide) (by decide) (by decide), eval_det_at .central 5 8 9 (by decide) (by decide) (by decide), eval_det_at .central 6 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 1 (by decide) (by decide) (by decide) true (sign_at_index hs 60 (0,2,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 77 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 83 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 105 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 5 7 (by decide) (by decide) (by decide) true (sign_at_index hs 3 (0,5,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 5 8 (by decide) (by decide) (by decide) false (sign_at_index hs 1 (0,5,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 10 (0,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 5 8 (by decide) (by decide) (by decide) false (sign_at_index hs 0 (2,5,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 108 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 25 (2,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 6 (by decide) (by decide) (by decide) true (sign_at_index hs 79 (3,4,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 97 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 28 (3,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 101 (3,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 102 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 53 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 112 (3,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 116 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 38 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 76 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 26 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 12 (4,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 17 (4,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 39 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 87 (5,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 93 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 32 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 13 (5,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 40 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 54 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 113 (1,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 37 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 6 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 34 (6,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 7 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 33 (7,8,9) false (by decide +kernel))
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

theorem geometryN0241 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0241) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0241_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0241, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 5 1 7 8 (by decide) ⟨(sign_at_index hs 6 (0,5,7) true (by decide +kernel)), (sign_at_index hs 85 (5,1,7) true (by decide +kernel)), (sign_at_index hs 86 (1,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 2 (0,5,8) true (by decide +kernel)), (sign_at_index hs 91 (5,1,8) true (by decide +kernel)), (sign_at_index hs 92 (1,0,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 6 (by decide) ⟨(sign_at_index hs 76 (2,3,6) true (by decide +kernel)), (sign_at_index hs 46 (3,5,6) true (by decide +kernel)), (sign_at_index hs 19 (5,2,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 6 9 (by decide) ⟨(sign_at_index hs 96 (4,5,9) true (by decide +kernel)), (sign_at_index hs 25 (5,6,9) true (by decide +kernel)), (sign_at_index hs 24 (6,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 1 7 8 (by decide) ⟨(sign_at_index hs 91 (5,1,8) true (by decide +kernel)), (sign_at_index hs 111 (1,7,8) true (by decide +kernel)), (sign_at_index hs 11 (7,5,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 49 (0,6,7) true (by decide +kernel)) (sign_at_index hs 52 (1,6,7) false (by decide +kernel))
      change _ ≤ (X 0).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 8 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 8 (0,8,7) true (by decide +kernel)) (sign_at_index hs 111 (1,8,7) false (by decide +kernel))
      change _ ≤ (X 2).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 13 (0,9,7) true (by decide +kernel)) (sign_at_index hs 113 (1,9,7) false (by decide +kernel))
      change _ ≤ (X 3).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (sign_at_index hs 50 (2,6,7) true (by decide +kernel)) (sign_at_index hs 51 (3,6,7) false (by decide +kernel))
      change _ ≤ (X 1).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (sign_at_index hs 28 (2,6,8) true (by decide +kernel)) (sign_at_index hs 108 (3,6,8) false (by decide +kernel))
      change _ ≤ (X 2).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (sign_at_index hs 23 (2,6,9) true (by decide +kernel)) (sign_at_index hs 110 (3,6,9) false (by decide +kernel))
      change _ ≤ (X 3).2-(X 0).2 at hf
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
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 2 5 1 7 8 (by decide) ⟨(sign_at_index hs 57 (0,2,5) true (by decide +kernel)), (sign_at_index hs 70 (2,5,1) true (by decide +kernel)), (sign_at_index hs 64 (5,1,0) true (by decide +kernel)), (sign_at_index hs 58 (1,0,2) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 81 (0,2,7) true (by decide +kernel)), (sign_at_index hs 4 (2,5,7) true (by decide +kernel)), (sign_at_index hs 85 (5,1,7) true (by decide +kernel)), (sign_at_index hs 86 (1,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 87 (0,2,8) true (by decide +kernel)), (sign_at_index hs 0 (2,5,8) true (by decide +kernel)), (sign_at_index hs 91 (5,1,8) true (by decide +kernel)), (sign_at_index hs 92 (1,0,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 5 (by decide) (by decide) (by decide), eval_det_at .central 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 6 1 7 (by decide) ⟨(sign_at_index hs 81 (0,2,7) true (by decide +kernel)), (sign_at_index hs 50 (2,6,7) true (by decide +kernel)), (sign_at_index hs 52 (6,1,7) true (by decide +kernel)), (sign_at_index hs 86 (1,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 6 (by decide) (by decide) (by decide), eval_det_at .central 0 6 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 6 9 (by decide) ⟨(sign_at_index hs 95 (3,4,9) true (by decide +kernel)), (sign_at_index hs 96 (4,5,9) true (by decide +kernel)), (sign_at_index hs 25 (5,6,9) true (by decide +kernel)), (sign_at_index hs 110 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 8 6 9 (by decide) ⟨(sign_at_index hs 95 (3,4,9) true (by decide +kernel)), (sign_at_index hs 37 (4,8,9) true (by decide +kernel)), (sign_at_index hs 32 (8,6,9) true (by decide +kernel)), (sign_at_index hs 110 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 8 (by decide) (by decide) (by decide), eval_det_at .central 3 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 9 8 (by decide) ⟨(sign_at_index hs 90 (4,5,8) true (by decide +kernel)), (sign_at_index hs 91 (5,1,8) true (by decide +kernel)), (sign_at_index hs 35 (1,9,8) true (by decide +kernel)), (sign_at_index hs 37 (9,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 1 (by decide) (by decide) (by decide), eval_det_at .central 4 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 55 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 75 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 81 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 103 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 2 (0,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 8 (0,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 106 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 50 (2,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 23 (2,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 14 (2,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 95 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 51 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 110 (3,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 36 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 96 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 24 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 10 (4,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 15 (4,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 37 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 91 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 30 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 25 (5,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 11 (5,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 52 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 111 (1,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 35 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 7 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 31 (7,8,9) false (by decide +kernel))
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

theorem geometryN0244 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0244) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0244_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0244, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 3 7 6 (by decide) ⟨(sign_at_index hs 101 (0,3,6) true (by decide +kernel)), (sign_at_index hs 49 (3,7,6) true (by decide +kernel)), (sign_at_index hs 47 (7,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 7 (by decide) ⟨(sign_at_index hs 9 (0,4,7) true (by decide +kernel)), (sign_at_index hs 39 (4,1,7) true (by decide +kernel)), (sign_at_index hs 84 (1,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 4 8 7 9 (by decide) ⟨(sign_at_index hs 9 (0,4,7) true (by decide +kernel)), (sign_at_index hs 2 (4,8,7) true (by decide +kernel)), (sign_at_index hs 0 (8,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 7 (0,4,9) true (by decide +kernel)), (sign_at_index hs 35 (4,8,9) true (by decide +kernel)), (sign_at_index hs 32 (8,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 6 1 7 (by decide) ⟨(sign_at_index hs 47 (0,6,7) true (by decide +kernel)), (sign_at_index hs 50 (6,1,7) true (by decide +kernel)), (sign_at_index hs 84 (1,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 6)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 6 (by decide) ⟨(sign_at_index hs 74 (2,3,6) true (by decide +kernel)), (sign_at_index hs 44 (3,5,6) true (by decide +kernel)), (sign_at_index hs 17 (5,2,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 3 8 6 7 (by decide) ⟨(sign_at_index hs 74 (2,3,6) true (by decide +kernel)), (sign_at_index hs 106 (3,8,6) true (by decide +kernel)), (sign_at_index hs 26 (8,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 80 (2,3,7) true (by decide +kernel)), (sign_at_index hs 110 (3,8,7) true (by decide +kernel)), (sign_at_index hs 1 (8,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 4 8 7 9 (by decide) ⟨(sign_at_index hs 8 (2,4,7) true (by decide +kernel)), (sign_at_index hs 2 (4,8,7) true (by decide +kernel)), (sign_at_index hs 1 (8,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 6 (2,4,9) true (by decide +kernel)), (sign_at_index hs 35 (4,8,9) true (by decide +kernel)), (sign_at_index hs 31 (8,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 6 1 7 (by decide) ⟨(sign_at_index hs 48 (2,6,7) true (by decide +kernel)), (sign_at_index hs 50 (6,1,7) true (by decide +kernel)), (sign_at_index hs 104 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 6)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 8 9 (by decide) ⟨(sign_at_index hs 93 (3,4,9) true (by decide +kernel)), (sign_at_index hs 35 (4,8,9) true (by decide +kernel)), (sign_at_index hs 34 (8,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 6 9 (by decide) ⟨(sign_at_index hs 94 (4,5,9) true (by decide +kernel)), (sign_at_index hs 23 (5,6,9) true (by decide +kernel)), (sign_at_index hs 22 (6,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 1 7 8 (by decide) ⟨(sign_at_index hs 89 (5,1,8) true (by decide +kernel)), (sign_at_index hs 109 (1,7,8) true (by decide +kernel)), (sign_at_index hs 3 (7,5,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 1 9 8 (by decide) ⟨(sign_at_index hs 89 (5,1,8) true (by decide +kernel)), (sign_at_index hs 33 (1,9,8) true (by decide +kernel)), (sign_at_index hs 36 (9,5,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 9 (by decide) (by decide) (by decide)]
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
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 7 6 (by decide) ⟨(sign_at_index hs 73 (0,2,6) true (by decide +kernel)), (sign_at_index hs 74 (2,3,6) true (by decide +kernel)), (sign_at_index hs 49 (3,7,6) true (by decide +kernel)), (sign_at_index hs 47 (7,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 6 8 7 (by decide) ⟨(sign_at_index hs 79 (0,2,7) true (by decide +kernel)), (sign_at_index hs 48 (2,6,7) true (by decide +kernel)), (sign_at_index hs 38 (6,8,7) true (by decide +kernel)), (sign_at_index hs 0 (8,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 6 (by decide) (by decide) (by decide), eval_det_at .central 0 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := three_quad_cost p 0 3 4 8 6 7 9 (by decide)
        ⟨(sign_at_index hs 57 (0,3,4) true (by decide +kernel)), (sign_at_index hs 87 (3,4,8) true (by decide +kernel)), (sign_at_index hs 5 (4,8,0) true (by decide +kernel)), (sign_at_index hs 46 (8,0,3) true (by decide +kernel))⟩ ⟨(sign_at_index hs 101 (0,3,6) true (by decide +kernel)), (sign_at_index hs 75 (3,4,6) true (by decide +kernel)), (sign_at_index hs 27 (4,8,6) true (by decide +kernel)), (sign_at_index hs 25 (8,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 102 (0,3,7) true (by decide +kernel)), (sign_at_index hs 81 (3,4,7) true (by decide +kernel)), (sign_at_index hs 2 (4,8,7) true (by decide +kernel)), (sign_at_index hs 0 (8,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 45 (0,3,9) true (by decide +kernel)), (sign_at_index hs 93 (3,4,9) true (by decide +kernel)), (sign_at_index hs 35 (4,8,9) true (by decide +kernel)), (sign_at_index hs 32 (8,0,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 3 4 (by decide) (by decide) (by decide), eval_det_at .central 0 4 8 (by decide) (by decide) (by decide)]
      norm_num [s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 4 7 6 (by decide) ⟨(sign_at_index hs 74 (2,3,6) true (by decide +kernel)), (sign_at_index hs 75 (3,4,6) true (by decide +kernel)), (sign_at_index hs 51 (4,7,6) true (by decide +kernel)), (sign_at_index hs 48 (7,2,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 3 4 (by decide) (by decide) (by decide), eval_det_at .central 2 4 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 4 9 6 (by decide) ⟨(sign_at_index hs 74 (2,3,6) true (by decide +kernel)), (sign_at_index hs 75 (3,4,6) true (by decide +kernel)), (sign_at_index hs 22 (4,9,6) true (by decide +kernel)), (sign_at_index hs 21 (9,2,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 3 4 (by decide) (by decide) (by decide), eval_det_at .central 2 4 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 6 9 (by decide) ⟨(sign_at_index hs 93 (3,4,9) true (by decide +kernel)), (sign_at_index hs 94 (4,5,9) true (by decide +kernel)), (sign_at_index hs 23 (5,6,9) true (by decide +kernel)), (sign_at_index hs 108 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 8 9 (by decide) ⟨(sign_at_index hs 93 (3,4,9) true (by decide +kernel)), (sign_at_index hs 94 (4,5,9) true (by decide +kernel)), (sign_at_index hs 36 (5,8,9) true (by decide +kernel)), (sign_at_index hs 34 (8,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 8 6 9 (by decide) ⟨(sign_at_index hs 93 (3,4,9) true (by decide +kernel)), (sign_at_index hs 35 (4,8,9) true (by decide +kernel)), (sign_at_index hs 30 (8,6,9) true (by decide +kernel)), (sign_at_index hs 108 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 8 (by decide) (by decide) (by decide), eval_det_at .central 3 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        4 5 1 7 8 9 (by decide) ⟨(sign_at_index hs 72 (4,5,1) true (by decide +kernel)), (sign_at_index hs 83 (5,1,7) true (by decide +kernel)), (sign_at_index hs 39 (1,7,4) true (by decide +kernel)), (sign_at_index hs 82 (7,4,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 88 (4,5,8) true (by decide +kernel)), (sign_at_index hs 89 (5,1,8) true (by decide +kernel)), (sign_at_index hs 109 (1,7,8) true (by decide +kernel)), (sign_at_index hs 2 (7,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 94 (4,5,9) true (by decide +kernel)), (sign_at_index hs 95 (5,1,9) true (by decide +kernel)), (sign_at_index hs 111 (1,7,9) true (by decide +kernel)), (sign_at_index hs 13 (7,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 1 (by decide) (by decide) (by decide), eval_det_at .central 4 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 7 6 9 (by decide) ⟨(sign_at_index hs 94 (4,5,9) true (by decide +kernel)), (sign_at_index hs 14 (5,7,9) true (by decide +kernel)), (sign_at_index hs 37 (7,6,9) true (by decide +kernel)), (sign_at_index hs 22 (6,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 7 (by decide) (by decide) (by decide), eval_det_at .central 4 7 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 53 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 4 (by decide) (by decide) (by decide) true (sign_at_index hs 54 (0,2,4) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 73 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 79 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 101 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 61 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 7 (by decide) (by decide) (by decide) true (sign_at_index hs 9 (0,4,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 7 (0,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 47 (0,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 20 (0,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 0 (0,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 11 (0,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 64 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 74 (2,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 5 9 (by decide) (by decide) (by decide) false (sign_at_index hs 15 (2,5,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 104 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 48 (2,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 21 (2,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 1 (2,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 12 (2,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 69 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 6 (by decide) (by decide) (by decide) true (sign_at_index hs 75 (3,4,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 93 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 24 (3,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 98 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 100 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 49 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 34 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 94 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 22 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 13 (4,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 35 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 89 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 28 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 23 (5,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 3 (5,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 14 (5,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 50 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 109 (1,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 33 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 6 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 37 (6,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 7 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 29 (7,8,9) false (by decide +kernel))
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

theorem geometryN0246 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0246) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', hprod⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0246_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0246, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 2 8 7 (by decide) ⟨(sign_at_index hs 81 (0,2,7) true (by decide +kernel)), (sign_at_index hs 3 (2,8,7) true (by decide +kernel)), (sign_at_index hs 2 (8,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 2 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 3 7 6 (by decide) ⟨(sign_at_index hs 103 (0,3,6) true (by decide +kernel)), (sign_at_index hs 51 (3,7,6) true (by decide +kernel)), (sign_at_index hs 49 (7,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 3 8 6 7 (by decide) ⟨(sign_at_index hs 103 (0,3,6) true (by decide +kernel)), (sign_at_index hs 108 (3,8,6) true (by decide +kernel)), (sign_at_index hs 27 (8,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 104 (0,3,7) true (by decide +kernel)), (sign_at_index hs 112 (3,8,7) true (by decide +kernel)), (sign_at_index hs 2 (8,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 3 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 5 9 (by decide) ⟨(sign_at_index hs 9 (0,4,9) true (by decide +kernel)), (sign_at_index hs 96 (4,5,9) true (by decide +kernel)), (sign_at_index hs 18 (5,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 7 (by decide) ⟨(sign_at_index hs 11 (0,4,7) true (by decide +kernel)), (sign_at_index hs 41 (4,1,7) true (by decide +kernel)), (sign_at_index hs 86 (1,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 4 8 7 9 (by decide) ⟨(sign_at_index hs 11 (0,4,7) true (by decide +kernel)), (sign_at_index hs 4 (4,8,7) true (by decide +kernel)), (sign_at_index hs 2 (8,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 9 (0,4,9) true (by decide +kernel)), (sign_at_index hs 37 (4,8,9) true (by decide +kernel)), (sign_at_index hs 34 (8,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 9 8 7 (by decide) ⟨(sign_at_index hs 13 (0,9,7) true (by decide +kernel)), (sign_at_index hs 31 (9,8,7) true (by decide +kernel)), (sign_at_index hs 2 (8,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 8 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 8) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 6 (by decide) ⟨(sign_at_index hs 76 (2,3,6) true (by decide +kernel)), (sign_at_index hs 46 (3,5,6) true (by decide +kernel)), (sign_at_index hs 19 (5,2,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 3 1 6 7 (by decide) ⟨(sign_at_index hs 76 (2,3,6) true (by decide +kernel)), (sign_at_index hs 99 (3,1,6) true (by decide +kernel)), (sign_at_index hs 105 (1,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 82 (2,3,7) true (by decide +kernel)), (sign_at_index hs 100 (3,1,7) true (by decide +kernel)), (sign_at_index hs 106 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 4 5 9 (by decide) ⟨(sign_at_index hs 8 (2,4,9) true (by decide +kernel)), (sign_at_index hs 96 (4,5,9) true (by decide +kernel)), (sign_at_index hs 17 (5,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 4 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 8 1 7 (by decide) ⟨(sign_at_index hs 3 (2,8,7) true (by decide +kernel)), (sign_at_index hs 111 (8,1,7) true (by decide +kernel)), (sign_at_index hs 106 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 8 9 (by decide) ⟨(sign_at_index hs 95 (3,4,9) true (by decide +kernel)), (sign_at_index hs 37 (4,8,9) true (by decide +kernel)), (sign_at_index hs 36 (8,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 8 (by decide) (by decide) (by decide)]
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
      have hf := hprod
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 7 6 (by decide) ⟨(sign_at_index hs 75 (0,2,6) true (by decide +kernel)), (sign_at_index hs 76 (2,3,6) true (by decide +kernel)), (sign_at_index hs 51 (3,7,6) true (by decide +kernel)), (sign_at_index hs 49 (7,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 2 4 8 7 9 (by decide) ⟨(sign_at_index hs 56 (0,2,4) true (by decide +kernel)), (sign_at_index hs 6 (2,4,8) true (by decide +kernel)), (sign_at_index hs 7 (4,8,0) true (by decide +kernel)), (sign_at_index hs 87 (8,0,2) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 81 (0,2,7) true (by decide +kernel)), (sign_at_index hs 10 (2,4,7) true (by decide +kernel)), (sign_at_index hs 4 (4,8,7) true (by decide +kernel)), (sign_at_index hs 2 (8,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 93 (0,2,9) true (by decide +kernel)), (sign_at_index hs 8 (2,4,9) true (by decide +kernel)), (sign_at_index hs 37 (4,8,9) true (by decide +kernel)), (sign_at_index hs 34 (8,0,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 4 (by decide) (by decide) (by decide), eval_det_at .central 0 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 9 8 7 (by decide) ⟨(sign_at_index hs 81 (0,2,7) true (by decide +kernel)), (sign_at_index hs 14 (2,9,7) true (by decide +kernel)), (sign_at_index hs 31 (9,8,7) true (by decide +kernel)), (sign_at_index hs 2 (8,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 9 (by decide) (by decide) (by decide), eval_det_at .central 0 9 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 9 7 6 (by decide) ⟨(sign_at_index hs 76 (2,3,6) true (by decide +kernel)), (sign_at_index hs 110 (3,9,6) true (by decide +kernel)), (sign_at_index hs 39 (9,7,6) true (by decide +kernel)), (sign_at_index hs 50 (7,2,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 3 9 (by decide) (by decide) (by decide), eval_det_at .central 2 9 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 9 8 6 (by decide) ⟨(sign_at_index hs 76 (2,3,6) true (by decide +kernel)), (sign_at_index hs 110 (3,9,6) true (by decide +kernel)), (sign_at_index hs 32 (9,8,6) true (by decide +kernel)), (sign_at_index hs 28 (8,2,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 3 9 (by decide) (by decide) (by decide), eval_det_at .central 2 9 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 8 9 (by decide) ⟨(sign_at_index hs 95 (3,4,9) true (by decide +kernel)), (sign_at_index hs 96 (4,5,9) true (by decide +kernel)), (sign_at_index hs 38 (5,8,9) true (by decide +kernel)), (sign_at_index hs 36 (8,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 8 7 9 (by decide) ⟨(sign_at_index hs 96 (4,5,9) true (by decide +kernel)), (sign_at_index hs 38 (5,8,9) true (by decide +kernel)), (sign_at_index hs 31 (8,7,9) true (by decide +kernel)), (sign_at_index hs 15 (7,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 8 (by decide) (by decide) (by decide), eval_det_at .central 4 8 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 55 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 9 (by decide) (by decide) (by decide) true (sign_at_index hs 93 (0,2,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 5 9 (by decide) (by decide) (by decide) false (sign_at_index hs 18 (0,5,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 2 (0,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 66 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 8 (2,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 0 (2,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 3 (2,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 71 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 7 (by decide) (by decide) (by decide) true (sign_at_index hs 83 (3,4,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 95 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 26 (3,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 36 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 96 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (4,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 15 (4,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 37 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 91 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 38 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 111 (1,7,8) true (by decide +kernel))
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
