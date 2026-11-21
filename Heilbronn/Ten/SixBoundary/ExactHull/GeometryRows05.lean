module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData01
public import Heilbronn.Ten.SixBoundary.ExactHull.Tables05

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

theorem geometryN0074 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0074) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', hprod⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0074_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0074, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 2 9 7 (by decide) ⟨(sign_at_index hs 86 (0,2,7) true (by decide +kernel)), (sign_at_index hs 3 (2,9,7) true (by decide +kernel)), (sign_at_index hs 2 (9,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 2 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 3 7 6 (by decide) ⟨(sign_at_index hs 108 (0,3,6) true (by decide +kernel)), (sign_at_index hs 56 (3,7,6) true (by decide +kernel)), (sign_at_index hs 54 (7,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 3 9 6 7 (by decide) ⟨(sign_at_index hs 108 (0,3,6) true (by decide +kernel)), (sign_at_index hs 115 (3,9,6) true (by decide +kernel)), (sign_at_index hs 19 (9,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 109 (0,3,7) true (by decide +kernel)), (sign_at_index hs 119 (3,9,7) true (by decide +kernel)), (sign_at_index hs 2 (9,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 7 (by decide) ⟨(sign_at_index hs 13 (0,4,7) true (by decide +kernel)), (sign_at_index hs 46 (4,1,7) true (by decide +kernel)), (sign_at_index hs 91 (1,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 8 1 7 9 (by decide) ⟨(sign_at_index hs 14 (0,8,7) true (by decide +kernel)), (sign_at_index hs 116 (8,1,7) true (by decide +kernel)), (sign_at_index hs 91 (1,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 10 (0,8,9) true (by decide +kernel)), (sign_at_index hs 40 (8,1,9) true (by decide +kernel)), (sign_at_index hs 103 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 8 9 7 (by decide) ⟨(sign_at_index hs 14 (0,8,7) true (by decide +kernel)), (sign_at_index hs 36 (8,9,7) true (by decide +kernel)), (sign_at_index hs 2 (9,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 8 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 6 (by decide) ⟨(sign_at_index hs 81 (2,3,6) true (by decide +kernel)), (sign_at_index hs 51 (3,5,6) true (by decide +kernel)), (sign_at_index hs 26 (5,2,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 3 1 6 7 (by decide) ⟨(sign_at_index hs 81 (2,3,6) true (by decide +kernel)), (sign_at_index hs 104 (3,1,6) true (by decide +kernel)), (sign_at_index hs 110 (1,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 87 (2,3,7) true (by decide +kernel)), (sign_at_index hs 105 (3,1,7) true (by decide +kernel)), (sign_at_index hs 111 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 8 1 7 9 (by decide) ⟨(sign_at_index hs 15 (2,8,7) true (by decide +kernel)), (sign_at_index hs 116 (8,1,7) true (by decide +kernel)), (sign_at_index hs 111 (1,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 8 (2,8,9) true (by decide +kernel)), (sign_at_index hs 40 (8,1,9) true (by decide +kernel)), (sign_at_index hs 48 (1,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 9 1 7 (by decide) ⟨(sign_at_index hs 3 (2,9,7) true (by decide +kernel)), (sign_at_index hs 118 (9,1,7) true (by decide +kernel)), (sign_at_index hs 111 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 9)] at hf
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
      have hf := hprod
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 7 6 (by decide) ⟨(sign_at_index hs 80 (0,2,6) true (by decide +kernel)), (sign_at_index hs 81 (2,3,6) true (by decide +kernel)), (sign_at_index hs 56 (3,7,6) true (by decide +kernel)), (sign_at_index hs 54 (7,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 8 9 7 (by decide) ⟨(sign_at_index hs 86 (0,2,7) true (by decide +kernel)), (sign_at_index hs 15 (2,8,7) true (by decide +kernel)), (sign_at_index hs 36 (8,9,7) true (by decide +kernel)), (sign_at_index hs 2 (9,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 8 (by decide) (by decide) (by decide), eval_det_at .central 0 8 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 4 8 9 7 (by decide) ⟨(sign_at_index hs 13 (0,4,7) true (by decide +kernel)), (sign_at_index hs 16 (4,8,7) true (by decide +kernel)), (sign_at_index hs 36 (8,9,7) true (by decide +kernel)), (sign_at_index hs 2 (9,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 4 8 (by decide) (by decide) (by decide), eval_det_at .central 0 8 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 8 7 6 (by decide) ⟨(sign_at_index hs 81 (2,3,6) true (by decide +kernel)), (sign_at_index hs 113 (3,8,6) true (by decide +kernel)), (sign_at_index hs 45 (8,7,6) true (by decide +kernel)), (sign_at_index hs 55 (7,2,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 3 8 (by decide) (by decide) (by decide), eval_det_at .central 2 8 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 7 8 (by decide) ⟨(sign_at_index hs 94 (3,4,8) true (by decide +kernel)), (sign_at_index hs 95 (4,5,8) true (by decide +kernel)), (sign_at_index hs 17 (5,7,8) true (by decide +kernel)), (sign_at_index hs 117 (7,3,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 9 7 8 (by decide) ⟨(sign_at_index hs 95 (4,5,8) true (by decide +kernel)), (sign_at_index hs 43 (5,9,8) true (by decide +kernel)), (sign_at_index hs 36 (9,7,8) true (by decide +kernel)), (sign_at_index hs 16 (7,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 9 (by decide) (by decide) (by decide), eval_det_at .central 4 9 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_first 2 3 8 1 6 9 (by decide)
        ⟨(sign_at_index hs 93 (2,3,8) true (by decide +kernel)), (sign_at_index hs 106 (3,8,1) true (by decide +kernel)), (sign_at_index hs 49 (8,1,2) true (by decide +kernel)), (sign_at_index hs 72 (1,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 81 (2,3,6) true (by decide +kernel)), (sign_at_index hs 113 (3,8,6) true (by decide +kernel)), (sign_at_index hs 112 (8,1,6) true (by decide +kernel)), (sign_at_index hs 110 (1,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 99 (2,3,9) true (by decide +kernel)), (sign_at_index hs 41 (3,8,9) true (by decide +kernel)), (sign_at_index hs 40 (8,1,9) true (by decide +kernel)), (sign_at_index hs 48 (1,2,9) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 31 (8,2,6) true (by decide +kernel)) (sign_at_index hs 8 (8,2,9) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 104 (3,1,6) true (by decide +kernel)) (sign_at_index hs 107 (3,1,9) false (by decide +kernel)))
      have hg := le_abs_self (sarea (V 2) (V 6) (V 9) - sarea (V 8) (V 6) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, Bool.false_eq_true, ite_false]
      rw [eval_det_at .central 2 3 8 (by decide) (by decide) (by decide), eval_det_at .central 2 8 1 (by decide) (by decide) (by decide), eval_det_at .central 2 6 9 (by decide) (by decide) (by decide), eval_det_at .central 8 6 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 60 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 86 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 68 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 11 (0,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 5 8 (by decide) (by decide) (by decide) false (sign_at_index hs 24 (0,5,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 14 (0,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 2 (0,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 71 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 9 (by decide) (by decide) (by decide) true (sign_at_index hs 99 (2,3,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 6 (2,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 5 8 (by decide) (by decide) (by decide) false (sign_at_index hs 23 (2,5,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 111 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 31 (2,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 3 (2,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 7 (by decide) (by decide) (by decide) true (sign_at_index hs 88 (3,4,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 94 (3,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 41 (3,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 95 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 42 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 96 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 9 (by decide) (by decide) (by decide) true (sign_at_index hs 102 (5,1,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 17 (5,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 5 (5,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 43 (5,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 118 (1,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 40 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 7 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 36 (7,8,9) true (by decide +kernel))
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

theorem geometryN0075 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0075) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0075_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0075, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 8 1 7 9 (by decide) ⟨(sign_at_index hs 12 (0,8,7) true (by decide +kernel)), (sign_at_index hs 114 (8,1,7) true (by decide +kernel)), (sign_at_index hs 89 (1,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 8 (0,8,9) true (by decide +kernel)), (sign_at_index hs 38 (8,1,9) true (by decide +kernel)), (sign_at_index hs 101 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 6 (by decide) ⟨(sign_at_index hs 79 (2,3,6) true (by decide +kernel)), (sign_at_index hs 49 (3,5,6) true (by decide +kernel)), (sign_at_index hs 24 (5,2,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 3 1 6 7 (by decide) ⟨(sign_at_index hs 79 (2,3,6) true (by decide +kernel)), (sign_at_index hs 102 (3,1,6) true (by decide +kernel)), (sign_at_index hs 108 (1,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 85 (2,3,7) true (by decide +kernel)), (sign_at_index hs 103 (3,1,7) true (by decide +kernel)), (sign_at_index hs 109 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 8 1 7 9 (by decide) ⟨(sign_at_index hs 13 (2,8,7) true (by decide +kernel)), (sign_at_index hs 114 (8,1,7) true (by decide +kernel)), (sign_at_index hs 109 (1,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 6 (2,8,9) true (by decide +kernel)), (sign_at_index hs 38 (8,1,9) true (by decide +kernel)), (sign_at_index hs 46 (1,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        4 5 7 8 9 (by decide) ⟨(sign_at_index hs 93 (4,5,8) true (by decide +kernel)), (sign_at_index hs 15 (5,7,8) true (by decide +kernel)), (sign_at_index hs 14 (7,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 99 (4,5,9) true (by decide +kernel)), (sign_at_index hs 3 (5,7,9) true (by decide +kernel)), (sign_at_index hs 2 (7,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 5 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 9 8 (by decide) ⟨(sign_at_index hs 93 (4,5,8) true (by decide +kernel)), (sign_at_index hs 41 (5,9,8) true (by decide +kernel)), (sign_at_index hs 40 (9,4,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 5 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 1 6 9 (by decide) ⟨(sign_at_index hs 100 (5,1,9) true (by decide +kernel)), (sign_at_index hs 112 (1,6,9) true (by decide +kernel)), (sign_at_index hs 20 (6,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 7 8 9 (by decide) ⟨(sign_at_index hs 3 (5,7,9) true (by decide +kernel)), (sign_at_index hs 34 (7,8,9) true (by decide +kernel)), (sign_at_index hs 41 (8,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 7 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        1 7 8 9 (by decide) ⟨(sign_at_index hs 116 (1,7,9) true (by decide +kernel)), (sign_at_index hs 34 (7,8,9) true (by decide +kernel)), (sign_at_index hs 38 (8,1,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 1 7 8 (by decide) (by decide) (by decide)]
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
        0 2 3 7 6 (by decide) ⟨(sign_at_index hs 78 (0,2,6) true (by decide +kernel)), (sign_at_index hs 79 (2,3,6) true (by decide +kernel)), (sign_at_index hs 54 (3,7,6) true (by decide +kernel)), (sign_at_index hs 52 (7,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 6 1 7 (by decide) ⟨(sign_at_index hs 84 (0,2,7) true (by decide +kernel)), (sign_at_index hs 53 (2,6,7) true (by decide +kernel)), (sign_at_index hs 55 (6,1,7) true (by decide +kernel)), (sign_at_index hs 89 (1,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 6 (by decide) (by decide) (by decide), eval_det_at .central 0 6 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 9 1 7 (by decide) ⟨(sign_at_index hs 84 (0,2,7) true (by decide +kernel)), (sign_at_index hs 1 (2,9,7) true (by decide +kernel)), (sign_at_index hs 116 (9,1,7) true (by decide +kernel)), (sign_at_index hs 89 (1,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 9 (by decide) (by decide) (by decide), eval_det_at .central 0 9 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := three_quad_cost p 2 3 8 1 6 7 9 (by decide)
        ⟨(sign_at_index hs 91 (2,3,8) true (by decide +kernel)), (sign_at_index hs 104 (3,8,1) true (by decide +kernel)), (sign_at_index hs 47 (8,1,2) true (by decide +kernel)), (sign_at_index hs 70 (1,2,3) true (by decide +kernel))⟩ ⟨(sign_at_index hs 79 (2,3,6) true (by decide +kernel)), (sign_at_index hs 111 (3,8,6) true (by decide +kernel)), (sign_at_index hs 110 (8,1,6) true (by decide +kernel)), (sign_at_index hs 108 (1,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 85 (2,3,7) true (by decide +kernel)), (sign_at_index hs 115 (3,8,7) true (by decide +kernel)), (sign_at_index hs 114 (8,1,7) true (by decide +kernel)), (sign_at_index hs 109 (1,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 97 (2,3,9) true (by decide +kernel)), (sign_at_index hs 39 (3,8,9) true (by decide +kernel)), (sign_at_index hs 38 (8,1,9) true (by decide +kernel)), (sign_at_index hs 46 (1,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 3 8 (by decide) (by decide) (by decide), eval_det_at .central 2 8 1 (by decide) (by decide) (by decide)]
      norm_num [s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 6 8 (by decide) ⟨(sign_at_index hs 92 (3,4,8) true (by decide +kernel)), (sign_at_index hs 93 (4,5,8) true (by decide +kernel)), (sign_at_index hs 31 (5,6,8) true (by decide +kernel)), (sign_at_index hs 111 (6,3,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 9 8 (by decide) ⟨(sign_at_index hs 92 (3,4,8) true (by decide +kernel)), (sign_at_index hs 93 (4,5,8) true (by decide +kernel)), (sign_at_index hs 41 (5,9,8) true (by decide +kernel)), (sign_at_index hs 39 (9,3,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 58 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 4 (by decide) (by decide) (by decide) true (sign_at_index hs 59 (0,2,4) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 78 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 84 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 7 (by decide) (by decide) (by decide) true (sign_at_index hs 11 (0,4,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 9 (0,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 89 (0,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 12 (0,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 0 (0,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 7 (2,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 109 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 29 (2,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 1 (2,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 6 (2,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 6 (by decide) (by decide) (by decide) true (sign_at_index hs 80 (3,4,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 7 (by decide) (by decide) (by decide) true (sign_at_index hs 86 (3,4,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 92 (3,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 98 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 102 (3,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 103 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 105 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 54 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 93 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 14 (4,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 40 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 9 (by decide) (by decide) (by decide) true (sign_at_index hs 100 (5,1,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 20 (5,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 3 (5,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 41 (5,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 55 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 112 (1,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 38 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 6 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 42 (6,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 6 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 37 (6,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 7 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 34 (7,8,9) true (by decide +kernel))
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

theorem geometryN0076 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0076) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0076_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0076, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 5 8 (by decide) ⟨(sign_at_index hs 13 (0,4,8) true (by decide +kernel)), (sign_at_index hs 97 (4,5,8) true (by decide +kernel)), (sign_at_index hs 26 (5,0,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 5 1 7 9 (by decide) ⟨(sign_at_index hs 3 (0,5,7) true (by decide +kernel)), (sign_at_index hs 92 (5,1,7) true (by decide +kernel)), (sign_at_index hs 93 (1,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 1 (0,5,9) true (by decide +kernel)), (sign_at_index hs 104 (5,1,9) true (by decide +kernel)), (sign_at_index hs 105 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 8 1 7 9 (by decide) ⟨(sign_at_index hs 16 (0,8,7) true (by decide +kernel)), (sign_at_index hs 118 (8,1,7) true (by decide +kernel)), (sign_at_index hs 93 (1,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 12 (0,8,9) true (by decide +kernel)), (sign_at_index hs 42 (8,1,9) true (by decide +kernel)), (sign_at_index hs 105 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 8 1 7 9 (by decide) ⟨(sign_at_index hs 17 (2,8,7) true (by decide +kernel)), (sign_at_index hs 118 (8,1,7) true (by decide +kernel)), (sign_at_index hs 113 (1,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 10 (2,8,9) true (by decide +kernel)), (sign_at_index hs 42 (8,1,9) true (by decide +kernel)), (sign_at_index hs 50 (1,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 1 7 9 (by decide) ⟨(sign_at_index hs 104 (5,1,9) true (by decide +kernel)), (sign_at_index hs 120 (1,7,9) true (by decide +kernel)), (sign_at_index hs 7 (7,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        1 7 8 9 (by decide) ⟨(sign_at_index hs 120 (1,7,9) true (by decide +kernel)), (sign_at_index hs 38 (7,8,9) true (by decide +kernel)), (sign_at_index hs 42 (8,1,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 1 7 8 (by decide) (by decide) (by decide)]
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
        0 2 3 7 6 (by decide) ⟨(sign_at_index hs 82 (0,2,6) true (by decide +kernel)), (sign_at_index hs 83 (2,3,6) true (by decide +kernel)), (sign_at_index hs 58 (3,7,6) true (by decide +kernel)), (sign_at_index hs 56 (7,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 6 1 7 (by decide) ⟨(sign_at_index hs 88 (0,2,7) true (by decide +kernel)), (sign_at_index hs 57 (2,6,7) true (by decide +kernel)), (sign_at_index hs 59 (6,1,7) true (by decide +kernel)), (sign_at_index hs 93 (1,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 6 (by decide) (by decide) (by decide), eval_det_at .central 0 6 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 9 1 7 (by decide) ⟨(sign_at_index hs 88 (0,2,7) true (by decide +kernel)), (sign_at_index hs 5 (2,9,7) true (by decide +kernel)), (sign_at_index hs 120 (9,1,7) true (by decide +kernel)), (sign_at_index hs 93 (1,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 9 (by decide) (by decide) (by decide), eval_det_at .central 0 9 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 6 9 1 7 (by decide) ⟨(sign_at_index hs 57 (2,6,7) true (by decide +kernel)), (sign_at_index hs 46 (6,9,7) true (by decide +kernel)), (sign_at_index hs 120 (9,1,7) true (by decide +kernel)), (sign_at_index hs 113 (1,2,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 6 9 (by decide) (by decide) (by decide), eval_det_at .central 2 9 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        4 5 1 7 8 9 (by decide) ⟨(sign_at_index hs 81 (4,5,1) true (by decide +kernel)), (sign_at_index hs 92 (5,1,7) true (by decide +kernel)), (sign_at_index hs 48 (1,7,4) true (by decide +kernel)), (sign_at_index hs 91 (7,4,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 97 (4,5,8) true (by decide +kernel)), (sign_at_index hs 98 (5,1,8) true (by decide +kernel)), (sign_at_index hs 118 (1,7,8) true (by decide +kernel)), (sign_at_index hs 18 (7,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 103 (4,5,9) true (by decide +kernel)), (sign_at_index hs 104 (5,1,9) true (by decide +kernel)), (sign_at_index hs 120 (1,7,9) true (by decide +kernel)), (sign_at_index hs 6 (7,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 1 (by decide) (by decide) (by decide), eval_det_at .central 4 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 9 7 8 (by decide) ⟨(sign_at_index hs 97 (4,5,8) true (by decide +kernel)), (sign_at_index hs 45 (5,9,8) true (by decide +kernel)), (sign_at_index hs 38 (9,7,8) true (by decide +kernel)), (sign_at_index hs 18 (7,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 9 (by decide) (by decide) (by decide), eval_det_at .central 4 9 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 1 7 8 9 (by decide) ⟨(sign_at_index hs 104 (5,1,9) true (by decide +kernel)), (sign_at_index hs 120 (1,7,9) true (by decide +kernel)), (sign_at_index hs 38 (7,8,9) true (by decide +kernel)), (sign_at_index hs 45 (8,5,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide), eval_det_at .central 5 7 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_first 2 3 5 1 6 9 (by decide)
        ⟨(sign_at_index hs 73 (2,3,5) true (by decide +kernel)), (sign_at_index hs 80 (3,5,1) true (by decide +kernel)), (sign_at_index hs 77 (5,1,2) true (by decide +kernel)), (sign_at_index hs 74 (1,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 83 (2,3,6) true (by decide +kernel)), (sign_at_index hs 53 (3,5,6) true (by decide +kernel)), (sign_at_index hs 86 (5,1,6) true (by decide +kernel)), (sign_at_index hs 112 (1,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 101 (2,3,9) true (by decide +kernel)), (sign_at_index hs 20 (3,5,9) true (by decide +kernel)), (sign_at_index hs 104 (5,1,9) true (by decide +kernel)), (sign_at_index hs 50 (1,2,9) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 28 (5,2,6) true (by decide +kernel)) (sign_at_index hs 0 (5,2,9) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 106 (3,1,6) true (by decide +kernel)) (sign_at_index hs 109 (3,1,9) false (by decide +kernel)))
      have hg := le_abs_self (sarea (V 2) (V 6) (V 9) - sarea (V 5) (V 6) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, Bool.false_eq_true, ite_false]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide), eval_det_at .central 2 5 1 (by decide) (by decide) (by decide), eval_det_at .central 2 6 9 (by decide) (by decide) (by decide), eval_det_at .central 5 6 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 62 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 82 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 88 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 110 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 13 (0,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 1 (0,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 56 (0,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (0,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 5 8 (by decide) (by decide) (by decide) false (sign_at_index hs 25 (2,5,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 113 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 33 (2,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 22 (2,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 17 (2,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 5 (2,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 10 (2,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 78 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 6 (by decide) (by decide) (by decide) true (sign_at_index hs 84 (3,4,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 96 (3,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 58 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 97 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 60 (4,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 18 (4,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 6 (4,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 44 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 9 (by decide) (by decide) (by decide) true (sign_at_index hs 104 (5,1,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 35 (5,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 19 (5,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 7 (5,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 45 (5,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 59 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 116 (1,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 120 (1,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 42 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 6 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 46 (6,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 6 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 41 (6,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 7 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 38 (7,8,9) true (by decide +kernel))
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

theorem geometryN0079 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0079) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  apply N0079_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0079, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 3 7 6 (by decide) ⟨(sign_at_index hs 90 (0,3,6) true (by decide +kernel)), (sign_at_index hs 38 (3,7,6) true (by decide +kernel)), (sign_at_index hs 36 (7,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        5 1 7 8 9 (by decide) ⟨(sign_at_index hs 78 (5,1,8) true (by decide +kernel)), (sign_at_index hs 98 (1,7,8) true (by decide +kernel)), (sign_at_index hs 6 (7,5,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 84 (5,1,9) true (by decide +kernel)), (sign_at_index hs 100 (1,7,9) true (by decide +kernel)), (sign_at_index hs 2 (7,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 10 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 17 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 18 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 19 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 9 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 7 6 (by decide) ⟨(sign_at_index hs 62 (0,2,6) true (by decide +kernel)), (sign_at_index hs 63 (2,3,6) true (by decide +kernel)), (sign_at_index hs 38 (3,7,6) true (by decide +kernel)), (sign_at_index hs 36 (7,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 58 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 86 (3,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 87 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 38 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 39 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0082 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0082) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0082_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0082, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 7 (by decide) ⟨(sign_at_index hs 7 (0,4,7) true (by decide +kernel)), (sign_at_index hs 33 (4,1,7) true (by decide +kernel)), (sign_at_index hs 78 (1,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 8 1 7 9 (by decide) ⟨(sign_at_index hs 8 (0,8,7) true (by decide +kernel)), (sign_at_index hs 103 (8,1,7) true (by decide +kernel)), (sign_at_index hs 78 (1,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 4 (0,8,9) true (by decide +kernel)), (sign_at_index hs 27 (8,1,9) true (by decide +kernel)), (sign_at_index hs 90 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 9 8 (by decide) ⟨(sign_at_index hs 82 (4,5,8) true (by decide +kernel)), (sign_at_index hs 30 (5,9,8) true (by decide +kernel)), (sign_at_index hs 29 (9,4,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 5 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 9 6 8 (by decide) ⟨(sign_at_index hs 30 (5,9,8) true (by decide +kernel)), (sign_at_index hs 26 (9,6,8) true (by decide +kernel)), (sign_at_index hs 20 (6,5,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 5) (V 6) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        1 7 8 9 (by decide) ⟨(sign_at_index hs 105 (1,7,9) true (by decide +kernel)), (sign_at_index hs 23 (7,8,9) true (by decide +kernel)), (sign_at_index hs 27 (8,1,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 1 7 8 (by decide) (by decide) (by decide)]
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
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 3 9 1 6 7 (by decide) ⟨(sign_at_index hs 39 (0,3,9) true (by decide +kernel)), (sign_at_index hs 94 (3,9,1) true (by decide +kernel)), (sign_at_index hs 90 (9,1,0) true (by decide +kernel)), (sign_at_index hs 53 (1,0,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 95 (0,3,6) true (by decide +kernel)), (sign_at_index hs 102 (3,9,6) true (by decide +kernel)), (sign_at_index hs 101 (9,1,6) true (by decide +kernel)), (sign_at_index hs 72 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 96 (0,3,7) true (by decide +kernel)), (sign_at_index hs 106 (3,9,7) true (by decide +kernel)), (sign_at_index hs 105 (9,1,7) true (by decide +kernel)), (sign_at_index hs 78 (1,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 3 9 (by decide) (by decide) (by decide), eval_det_at .central 0 9 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := three_quad_cost p 0 4 5 1 7 8 9 (by decide)
        ⟨(sign_at_index hs 54 (0,4,5) true (by decide +kernel)), (sign_at_index hs 66 (4,5,1) true (by decide +kernel)), (sign_at_index hs 56 (5,1,0) true (by decide +kernel)), (sign_at_index hs 55 (1,0,4) true (by decide +kernel))⟩ ⟨(sign_at_index hs 7 (0,4,7) true (by decide +kernel)), (sign_at_index hs 76 (4,5,7) true (by decide +kernel)), (sign_at_index hs 77 (5,1,7) true (by decide +kernel)), (sign_at_index hs 78 (1,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 5 (0,4,8) true (by decide +kernel)), (sign_at_index hs 82 (4,5,8) true (by decide +kernel)), (sign_at_index hs 83 (5,1,8) true (by decide +kernel)), (sign_at_index hs 84 (1,0,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 1 (0,4,9) true (by decide +kernel)), (sign_at_index hs 88 (4,5,9) true (by decide +kernel)), (sign_at_index hs 89 (5,1,9) true (by decide +kernel)), (sign_at_index hs 90 (1,0,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 4 5 (by decide) (by decide) (by decide), eval_det_at .central 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        3 5 1 7 8 9 (by decide) ⟨(sign_at_index hs 65 (3,5,1) true (by decide +kernel)), (sign_at_index hs 77 (5,1,7) true (by decide +kernel)), (sign_at_index hs 92 (1,7,3) true (by decide +kernel)), (sign_at_index hs 37 (7,3,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 16 (3,5,8) true (by decide +kernel)), (sign_at_index hs 83 (5,1,8) true (by decide +kernel)), (sign_at_index hs 103 (1,7,8) true (by decide +kernel)), (sign_at_index hs 104 (7,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 15 (3,5,9) true (by decide +kernel)), (sign_at_index hs 89 (5,1,9) true (by decide +kernel)), (sign_at_index hs 105 (1,7,9) true (by decide +kernel)), (sign_at_index hs 106 (7,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 5 1 (by decide) (by decide) (by decide), eval_det_at .central 3 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        4 5 1 7 8 9 (by decide) ⟨(sign_at_index hs 66 (4,5,1) true (by decide +kernel)), (sign_at_index hs 77 (5,1,7) true (by decide +kernel)), (sign_at_index hs 33 (1,7,4) true (by decide +kernel)), (sign_at_index hs 76 (7,4,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 82 (4,5,8) true (by decide +kernel)), (sign_at_index hs 83 (5,1,8) true (by decide +kernel)), (sign_at_index hs 103 (1,7,8) true (by decide +kernel)), (sign_at_index hs 10 (7,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 88 (4,5,9) true (by decide +kernel)), (sign_at_index hs 89 (5,1,9) true (by decide +kernel)), (sign_at_index hs 105 (1,7,9) true (by decide +kernel)), (sign_at_index hs 21 (7,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 1 (by decide) (by decide) (by decide), eval_det_at .central 4 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 1 7 8 9 (by decide) ⟨(sign_at_index hs 89 (5,1,9) true (by decide +kernel)), (sign_at_index hs 105 (1,7,9) true (by decide +kernel)), (sign_at_index hs 23 (7,8,9) true (by decide +kernel)), (sign_at_index hs 30 (8,5,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide), eval_det_at .central 5 7 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 47 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 67 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 95 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 5 (0,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 13 (0,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 8 (0,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 58 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 18 (2,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 63 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 81 (3,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 5 6 (by decide) (by decide) (by decide) true (sign_at_index hs 38 (3,5,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 16 (3,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 91 (3,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 43 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 100 (3,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 102 (3,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 82 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 24 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 10 (4,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 21 (4,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 29 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 83 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 9 (by decide) (by decide) (by decide) true (sign_at_index hs 89 (5,1,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 20 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 14 (5,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 11 (5,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 30 (5,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 44 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 101 (1,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 105 (1,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 27 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 6 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 31 (6,7,9) false (by decide +kernel))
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

theorem geometryN0084 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0084) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  apply N0084_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0084, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 2 8 6 (by decide) ⟨(sign_at_index hs 60 (0,2,6) true (by decide +kernel)), (sign_at_index hs 11 (2,8,6) true (by decide +kernel)), (sign_at_index hs 10 (8,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 2 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 3 1 6 7 (by decide) ⟨(sign_at_index hs 61 (2,3,6) true (by decide +kernel)), (sign_at_index hs 84 (3,1,6) true (by decide +kernel)), (sign_at_index hs 90 (1,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 67 (2,3,7) true (by decide +kernel)), (sign_at_index hs 85 (3,1,7) true (by decide +kernel)), (sign_at_index hs 91 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 6 1 7 (by decide) ⟨(sign_at_index hs 35 (2,6,7) true (by decide +kernel)), (sign_at_index hs 37 (6,1,7) true (by decide +kernel)), (sign_at_index hs 91 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 6)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.three_triangle_cost (t := .affine) p.clearance
        2 8 1 6 7 9 (by decide) ⟨(sign_at_index hs 11 (2,8,6) true (by decide +kernel)), (sign_at_index hs 92 (8,1,6) true (by decide +kernel)), (sign_at_index hs 90 (1,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 9 (2,8,7) true (by decide +kernel)), (sign_at_index hs 96 (8,1,7) true (by decide +kernel)), (sign_at_index hs 91 (1,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 1 (2,8,9) true (by decide +kernel)), (sign_at_index hs 20 (8,1,9) true (by decide +kernel)), (sign_at_index hs 28 (1,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 0 (by decide)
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
  · exact boxFactor_nonneg hbox 21 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 22 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 23 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 4 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 8 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := three_quad_cost p 0 2 8 1 6 7 9 (by decide)
        ⟨(sign_at_index hs 72 (0,2,8) true (by decide +kernel)), (sign_at_index hs 29 (2,8,1) true (by decide +kernel)), (sign_at_index hs 77 (8,1,0) true (by decide +kernel)), (sign_at_index hs 43 (1,0,2) true (by decide +kernel))⟩ ⟨(sign_at_index hs 60 (0,2,6) true (by decide +kernel)), (sign_at_index hs 11 (2,8,6) true (by decide +kernel)), (sign_at_index hs 92 (8,1,6) true (by decide +kernel)), (sign_at_index hs 65 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 66 (0,2,7) true (by decide +kernel)), (sign_at_index hs 9 (2,8,7) true (by decide +kernel)), (sign_at_index hs 96 (8,1,7) true (by decide +kernel)), (sign_at_index hs 71 (1,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 78 (0,2,9) true (by decide +kernel)), (sign_at_index hs 1 (2,8,9) true (by decide +kernel)), (sign_at_index hs 20 (8,1,9) true (by decide +kernel)), (sign_at_index hs 83 (1,0,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 8 (by decide) (by decide) (by decide), eval_det_at .central 0 8 1 (by decide) (by decide) (by decide)]
      norm_num [s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 1 7 8 9 (by decide) ⟨(sign_at_index hs 82 (5,1,9) true (by decide +kernel)), (sign_at_index hs 98 (1,7,9) true (by decide +kernel)), (sign_at_index hs 16 (7,8,9) true (by decide +kernel)), (sign_at_index hs 23 (8,5,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide), eval_det_at .central 5 7 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 60 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 48 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 5 8 (by decide) (by decide) (by decide) false (sign_at_index hs 3 (0,5,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 10 (0,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 51 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 2 (2,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 35 (2,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 11 (2,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 9 (2,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 74 (3,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 36 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 75 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 76 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 13 (5,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 37 (1,6,7) false (by decide +kernel))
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
  exact List.forall_mem_nil _

end

end Heilbronn.Ten.SixBoundary.ExactHull
