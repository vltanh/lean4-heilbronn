module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData07
public import Heilbronn.Ten.SixBoundary.ExactHull.Tables36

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

theorem geometryN0521 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0521) : False := by
  have p := q.lower
  have hbox := q.mixed_box hP hQ
  apply N0521_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0521, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 3 4 7 9 (by decide) ⟨(sign_at_index hs 90 (2,3,7) true (by decide +kernel)), (sign_at_index hs 91 (3,4,7) true (by decide +kernel)), (sign_at_index hs 5 (4,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 102 (2,3,9) true (by decide +kernel)), (sign_at_index hs 103 (3,4,9) true (by decide +kernel)), (sign_at_index hs 1 (4,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 3 4 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0522 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0522) : False := by
  have p := q.lower
  have hbox := q.mixed_box hP hQ
  have hfloor := mixed_support_area p.anchors p.clearance (by decide)
    p.lowerP p.lowerQ hP hQ
  have hsums := q.diagonal_sums .mixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0522_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0522, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 5 1 6 8 (by decide) ⟨(sign_at_index hs 19 (0,5,6) true (by decide +kernel)), (sign_at_index hs 83 (5,1,6) true (by decide +kernel)), (sign_at_index hs 84 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 17 (0,5,8) true (by decide +kernel)), (sign_at_index hs 95 (5,1,8) true (by decide +kernel)), (sign_at_index hs 96 (1,0,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 7 (by decide) ⟨(sign_at_index hs 86 (2,3,7) true (by decide +kernel)), (sign_at_index hs 47 (3,5,7) true (by decide +kernel)), (sign_at_index hs 2 (5,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 9 7 (by decide) ⟨(sign_at_index hs 86 (2,3,7) true (by decide +kernel)), (sign_at_index hs 118 (3,9,7) true (by decide +kernel)), (sign_at_index hs 5 (9,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 6 7 9 (by decide) ⟨(sign_at_index hs 87 (3,4,7) true (by decide +kernel)), (sign_at_index hs 57 (4,6,7) true (by decide +kernel)), (sign_at_index hs 55 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 99 (3,4,9) true (by decide +kernel)), (sign_at_index hs 15 (4,6,9) true (by decide +kernel)), (sign_at_index hs 114 (6,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 7 9 (by decide) ⟨(sign_at_index hs 100 (4,5,9) true (by decide +kernel)), (sign_at_index hs 7 (5,7,9) true (by decide +kernel)), (sign_at_index hs 6 (7,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 4 5 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 6 7 9 (by decide) ⟨(sign_at_index hs 15 (4,6,9) true (by decide +kernel)), (sign_at_index hs 31 (6,7,9) true (by decide +kernel)), (sign_at_index hs 6 (7,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 4 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 0 (by decide)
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
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 1 7 9 (by decide) ⟨(sign_at_index hs 99 (3,4,9) true (by decide +kernel)), (sign_at_index hs 12 (4,1,9) true (by decide +kernel)), (sign_at_index hs 117 (1,7,9) true (by decide +kernel)), (sign_at_index hs 118 (7,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 3 4 1 (by decide) (by decide) (by decide), eval_det_at .mixed 3 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 9 8 (by decide) ⟨(sign_at_index hs 94 (4,5,8) true (by decide +kernel)), (sign_at_index hs 95 (5,1,8) true (by decide +kernel)), (sign_at_index hs 37 (1,9,8) true (by decide +kernel)), (sign_at_index hs 39 (9,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 5 1 (by decide) (by decide) (by decide), eval_det_at .mixed 4 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 59 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 108 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 5 6 (by decide) (by decide) (by decide) true (sign_at_index hs 19 (0,5,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 13 (0,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 4 (0,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 86 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 5 7 (by decide) (by decide) (by decide) false (sign_at_index hs 2 (2,5,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 5 9 (by decide) (by decide) (by decide) false (sign_at_index hs 0 (2,5,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 109 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 5 (2,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 7 (by decide) (by decide) (by decide) true (sign_at_index hs 87 (3,4,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 99 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 104 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 55 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 118 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 15 (4,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 6 (4,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 7 (5,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 117 (1,7,9) true (by decide +kernel))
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
      have hf := hsums.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0523 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0523) : False := by
  have p := q.lower
  have hbox := q.mixed_box hP hQ
  have hfloor := mixed_support_area p.anchors p.clearance (by decide)
    p.lowerP p.lowerQ hP hQ
  have hsums := q.diagonal_sums .mixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0523_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0523, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 6 (by decide) ⟨(sign_at_index hs 17 (0,4,6) true (by decide +kernel)), (sign_at_index hs 41 (4,1,6) true (by decide +kernel)), (sign_at_index hs 81 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 8 9 (by decide) ⟨(sign_at_index hs 96 (3,4,9) true (by decide +kernel)), (sign_at_index hs 36 (4,8,9) true (by decide +kernel)), (sign_at_index hs 35 (8,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 8 7 9 (by decide) ⟨(sign_at_index hs 36 (4,8,9) true (by decide +kernel)), (sign_at_index hs 30 (8,7,9) true (by decide +kernel)), (sign_at_index hs 3 (7,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 4 7 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 4) (V 7) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        5 1 7 8 9 (by decide) ⟨(sign_at_index hs 92 (5,1,8) true (by decide +kernel)), (sign_at_index hs 112 (1,7,8) true (by decide +kernel)), (sign_at_index hs 8 (7,5,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 98 (5,1,9) true (by decide +kernel)), (sign_at_index hs 114 (1,7,9) true (by decide +kernel)), (sign_at_index hs 4 (7,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 5 1 7 (by decide) (by decide) (by decide)]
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
      have hf := hmix.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 3 4 8 7 9 (by decide) ⟨(sign_at_index hs 60 (0,3,4) true (by decide +kernel)), (sign_at_index hs 90 (3,4,8) true (by decide +kernel)), (sign_at_index hs 15 (4,8,0) true (by decide +kernel)), (sign_at_index hs 47 (8,0,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 105 (0,3,7) true (by decide +kernel)), (sign_at_index hs 84 (3,4,7) true (by decide +kernel)), (sign_at_index hs 7 (4,8,7) true (by decide +kernel)), (sign_at_index hs 5 (8,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 46 (0,3,9) true (by decide +kernel)), (sign_at_index hs 96 (3,4,9) true (by decide +kernel)), (sign_at_index hs 36 (4,8,9) true (by decide +kernel)), (sign_at_index hs 33 (8,0,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 0 3 4 (by decide) (by decide) (by decide), eval_det_at .mixed 0 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 3 8 6 7 (by decide) ⟨(sign_at_index hs 105 (0,3,7) true (by decide +kernel)), (sign_at_index hs 113 (3,8,7) true (by decide +kernel)), (sign_at_index hs 29 (8,6,7) true (by decide +kernel)), (sign_at_index hs 50 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 0 3 8 (by decide) (by decide) (by decide), eval_det_at .mixed 0 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 9 8 1 6 (by decide) ⟨(sign_at_index hs 10 (0,9,6) true (by decide +kernel)), (sign_at_index hs 31 (9,8,6) true (by decide +kernel)), (sign_at_index hs 108 (8,1,6) true (by decide +kernel)), (sign_at_index hs 81 (1,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 0 9 8 (by decide) (by decide) (by decide), eval_det_at .mixed 0 8 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        3 4 8 6 7 9 (by decide) ⟨(sign_at_index hs 90 (3,4,8) true (by decide +kernel)), (sign_at_index hs 26 (4,8,6) true (by decide +kernel)), (sign_at_index hs 109 (8,6,3) true (by decide +kernel)), (sign_at_index hs 78 (6,3,4) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 84 (3,4,7) true (by decide +kernel)), (sign_at_index hs 7 (4,8,7) true (by decide +kernel)), (sign_at_index hs 29 (8,6,7) true (by decide +kernel)), (sign_at_index hs 52 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 96 (3,4,9) true (by decide +kernel)), (sign_at_index hs 36 (4,8,9) true (by decide +kernel)), (sign_at_index hs 31 (8,6,9) true (by decide +kernel)), (sign_at_index hs 111 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 3 4 8 (by decide) (by decide) (by decide), eval_det_at .mixed 3 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 8 7 9 (by decide) ⟨(sign_at_index hs 97 (4,5,9) true (by decide +kernel)), (sign_at_index hs 37 (5,8,9) true (by decide +kernel)), (sign_at_index hs 30 (8,7,9) true (by decide +kernel)), (sign_at_index hs 3 (7,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 5 8 (by decide) (by decide) (by decide), eval_det_at .mixed 4 8 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 8 6 7 9 (by decide) ⟨(sign_at_index hs 36 (4,8,9) true (by decide +kernel)), (sign_at_index hs 31 (8,6,9) true (by decide +kernel)), (sign_at_index hs 28 (6,7,9) true (by decide +kernel)), (sign_at_index hs 3 (7,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 8 6 (by decide) (by decide) (by decide), eval_det_at .mixed 4 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 56 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 76 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 105 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 3 9 (by decide) (by decide) (by decide) true (sign_at_index hs 46 (0,3,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 64 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 5 6 (by decide) (by decide) (by decide) true (sign_at_index hs 16 (0,5,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 14 (0,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 81 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 24 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 10 (0,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 1 (0,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 33 (0,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 67 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 106 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 8 (by decide) (by decide) (by decide) false (sign_at_index hs 43 (2,1,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 25 (2,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 6 (2,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 2 (2,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 72 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 96 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 5 7 (by decide) (by decide) (by decide) true (sign_at_index hs 44 (3,5,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 101 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 52 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 111 (3,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 113 (3,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 115 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 35 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 7 (by decide) (by decide) (by decide) true (sign_at_index hs 85 (4,5,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 91 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 97 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 12 (4,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 36 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 27 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (5,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 37 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 108 (1,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 34 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 6 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 29 (6,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 6 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 31 (6,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 7 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 30 (7,8,9) false (by decide +kernel))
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

theorem geometryN0524 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0524) : False := by
  have p := q.lower
  have hbox := q.mixed_box hP hQ
  have hfloor := mixed_support_area p.anchors p.clearance (by decide)
    p.lowerP p.lowerQ hP hQ
  have hsums := q.diagonal_sums .mixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0524_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0524, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 2 9 7 (by decide) ⟨(sign_at_index hs 85 (0,2,7) true (by decide +kernel)), (sign_at_index hs 5 (2,9,7) true (by decide +kernel)), (sign_at_index hs 4 (9,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 2 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 6 (by decide) ⟨(sign_at_index hs 20 (0,4,6) true (by decide +kernel)), (sign_at_index hs 44 (4,1,6) true (by decide +kernel)), (sign_at_index hs 84 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 5 1 6 8 (by decide) ⟨(sign_at_index hs 19 (0,5,6) true (by decide +kernel)), (sign_at_index hs 83 (5,1,6) true (by decide +kernel)), (sign_at_index hs 84 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 17 (0,5,8) true (by decide +kernel)), (sign_at_index hs 95 (5,1,8) true (by decide +kernel)), (sign_at_index hs 96 (1,0,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 8 1 6 (by decide) ⟨(sign_at_index hs 27 (0,8,6) true (by decide +kernel)), (sign_at_index hs 111 (8,1,6) true (by decide +kernel)), (sign_at_index hs 84 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 9 1 6 (by decide) ⟨(sign_at_index hs 13 (0,9,6) true (by decide +kernel)), (sign_at_index hs 113 (9,1,6) true (by decide +kernel)), (sign_at_index hs 84 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 8 7 (by decide) ⟨(sign_at_index hs 86 (2,3,7) true (by decide +kernel)), (sign_at_index hs 116 (3,8,7) true (by decide +kernel)), (sign_at_index hs 9 (8,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 3 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 9 6 7 (by decide) ⟨(sign_at_index hs 5 (2,9,7) true (by decide +kernel)), (sign_at_index hs 31 (9,6,7) true (by decide +kernel)), (sign_at_index hs 54 (6,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 6) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 1 6 7 (by decide) ⟨(sign_at_index hs 104 (3,1,7) true (by decide +kernel)), (sign_at_index hs 56 (1,6,7) true (by decide +kernel)), (sign_at_index hs 55 (6,3,7) true (by decide +kernel))⟩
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
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 2 3 4 7 9 (by decide) ⟨(sign_at_index hs 59 (0,2,3) true (by decide +kernel)), (sign_at_index hs 69 (2,3,4) true (by decide +kernel)), (sign_at_index hs 63 (3,4,0) true (by decide +kernel)), (sign_at_index hs 60 (4,0,2) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 85 (0,2,7) true (by decide +kernel)), (sign_at_index hs 86 (2,3,7) true (by decide +kernel)), (sign_at_index hs 87 (3,4,7) true (by decide +kernel)), (sign_at_index hs 3 (4,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 97 (0,2,9) true (by decide +kernel)), (sign_at_index hs 98 (2,3,9) true (by decide +kernel)), (sign_at_index hs 99 (3,4,9) true (by decide +kernel)), (sign_at_index hs 1 (4,0,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 0 2 3 (by decide) (by decide) (by decide), eval_det_at .mixed 0 3 4 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 9 7 (by decide) ⟨(sign_at_index hs 85 (0,2,7) true (by decide +kernel)), (sign_at_index hs 86 (2,3,7) true (by decide +kernel)), (sign_at_index hs 118 (3,9,7) true (by decide +kernel)), (sign_at_index hs 4 (9,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 0 2 3 (by decide) (by decide) (by decide), eval_det_at .mixed 0 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 9 6 7 (by decide) ⟨(sign_at_index hs 85 (0,2,7) true (by decide +kernel)), (sign_at_index hs 5 (2,9,7) true (by decide +kernel)), (sign_at_index hs 31 (9,6,7) true (by decide +kernel)), (sign_at_index hs 53 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 0 2 9 (by decide) (by decide) (by decide), eval_det_at .mixed 0 9 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 9 8 (by decide) ⟨(sign_at_index hs 94 (4,5,8) true (by decide +kernel)), (sign_at_index hs 95 (5,1,8) true (by decide +kernel)), (sign_at_index hs 37 (1,9,8) true (by decide +kernel)), (sign_at_index hs 39 (9,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 5 1 (by decide) (by decide) (by decide), eval_det_at .mixed 4 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 0 2 9 1 6 7 (by decide)
        ⟨(sign_at_index hs 97 (0,2,9) true (by decide +kernel)), (sign_at_index hs 45 (2,9,1) true (by decide +kernel)), (sign_at_index hs 102 (9,1,0) true (by decide +kernel)), (sign_at_index hs 62 (1,0,2) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 79 (0,2,6) true (by decide +kernel)), (sign_at_index hs 14 (2,9,6) true (by decide +kernel)), (sign_at_index hs 113 (9,1,6) true (by decide +kernel)), (sign_at_index hs 84 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 85 (0,2,7) true (by decide +kernel)), (sign_at_index hs 5 (2,9,7) true (by decide +kernel)), (sign_at_index hs 117 (9,1,7) true (by decide +kernel)), (sign_at_index hs 90 (1,0,7) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 109 (2,1,6) true (by decide +kernel)) (sign_at_index hs 110 (2,1,7) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 13 (0,9,6) true (by decide +kernel)) (sign_at_index hs 4 (0,9,7) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 2) (V 6) (V 7) - sarea (V 1) (V 6) (V 7))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .mixed 0 2 9 (by decide) (by decide) (by decide), eval_det_at .mixed 0 9 1 (by decide) (by decide) (by decide), eval_det_at .mixed 2 6 7 (by decide) (by decide) (by decide), eval_det_at .mixed 1 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 59 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 4 7 (by decide) (by decide) (by decide) false (sign_at_index hs 3 (0,4,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 5 6 (by decide) (by decide) (by decide) true (sign_at_index hs 19 (0,5,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 17 (0,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 84 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 53 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 27 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 4 (0,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 70 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 109 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 110 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 54 (2,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 28 (2,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 9 (2,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 5 (2,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 75 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 99 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 104 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 55 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 116 (3,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 38 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 7 (by decide) (by decide) (by decide) true (sign_at_index hs 88 (4,5,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 94 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 100 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 15 (4,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 6 (4,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 39 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 30 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 7 (5,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 115 (1,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 37 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 6 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 31 (6,7,9) true (by decide +kernel))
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

theorem geometryN0525 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0525) : False := by
  have p := q.lower
  have hbox := q.mixed_box hP hQ
  have hfloor := mixed_support_area p.anchors p.clearance (by decide)
    p.lowerP p.lowerQ hP hQ
  have hsums := q.diagonal_sums .mixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0525_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0525, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 6 (by decide) ⟨(sign_at_index hs 20 (0,4,6) true (by decide +kernel)), (sign_at_index hs 44 (4,1,6) true (by decide +kernel)), (sign_at_index hs 84 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 8 1 6 (by decide) ⟨(sign_at_index hs 27 (0,8,6) true (by decide +kernel)), (sign_at_index hs 111 (8,1,6) true (by decide +kernel)), (sign_at_index hs 84 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 4 6 7 9 (by decide) ⟨(sign_at_index hs 2 (2,4,7) true (by decide +kernel)), (sign_at_index hs 57 (4,6,7) true (by decide +kernel)), (sign_at_index hs 54 (6,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (2,4,9) true (by decide +kernel)), (sign_at_index hs 15 (4,6,9) true (by decide +kernel)), (sign_at_index hs 14 (6,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 4 8 7 9 (by decide) ⟨(sign_at_index hs 2 (2,4,7) true (by decide +kernel)), (sign_at_index hs 10 (4,8,7) true (by decide +kernel)), (sign_at_index hs 9 (8,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (2,4,9) true (by decide +kernel)), (sign_at_index hs 39 (4,8,9) true (by decide +kernel)), (sign_at_index hs 35 (8,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 6 7 9 (by decide) ⟨(sign_at_index hs 87 (3,4,7) true (by decide +kernel)), (sign_at_index hs 57 (4,6,7) true (by decide +kernel)), (sign_at_index hs 55 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 99 (3,4,9) true (by decide +kernel)), (sign_at_index hs 15 (4,6,9) true (by decide +kernel)), (sign_at_index hs 114 (6,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 1 6 7 (by decide) ⟨(sign_at_index hs 104 (3,1,7) true (by decide +kernel)), (sign_at_index hs 56 (1,6,7) true (by decide +kernel)), (sign_at_index hs 55 (6,3,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 7 9 (by decide) ⟨(sign_at_index hs 100 (4,5,9) true (by decide +kernel)), (sign_at_index hs 7 (5,7,9) true (by decide +kernel)), (sign_at_index hs 6 (7,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 4 5 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 0 (by decide)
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
  · exact boxFactor_nonneg hbox 23 (by decide)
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
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        4 5 1 7 8 9 (by decide) ⟨(sign_at_index hs 78 (4,5,1) true (by decide +kernel)), (sign_at_index hs 89 (5,1,7) true (by decide +kernel)), (sign_at_index hs 43 (1,7,4) true (by decide +kernel)), (sign_at_index hs 88 (7,4,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 94 (4,5,8) true (by decide +kernel)), (sign_at_index hs 95 (5,1,8) true (by decide +kernel)), (sign_at_index hs 115 (1,7,8) true (by decide +kernel)), (sign_at_index hs 10 (7,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 100 (4,5,9) true (by decide +kernel)), (sign_at_index hs 101 (5,1,9) true (by decide +kernel)), (sign_at_index hs 117 (1,7,9) true (by decide +kernel)), (sign_at_index hs 6 (7,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 5 1 (by decide) (by decide) (by decide), eval_det_at .mixed 4 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 6 7 9 (by decide) ⟨(sign_at_index hs 100 (4,5,9) true (by decide +kernel)), (sign_at_index hs 16 (5,6,9) true (by decide +kernel)), (sign_at_index hs 31 (6,7,9) true (by decide +kernel)), (sign_at_index hs 6 (7,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 5 6 (by decide) (by decide) (by decide), eval_det_at .mixed 4 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 59 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 79 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 84 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 27 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 70 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 104 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 55 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 56 (1,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 111 (1,6,8) true (by decide +kernel))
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

theorem geometryN0527 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0527) : False := by
  have p := q.lower
  have hbox := q.mixed_box hP hQ
  have hfloor := mixed_support_area p.anchors p.clearance (by decide)
    p.lowerP p.lowerQ hP hQ
  have hsums := q.diagonal_sums .mixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0527_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0527, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 2 1 6 (by decide) ⟨(sign_at_index hs 75 (0,2,6) true (by decide +kernel)), (sign_at_index hs 105 (2,1,6) true (by decide +kernel)), (sign_at_index hs 80 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 2 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 6 (by decide) ⟨(sign_at_index hs 16 (0,4,6) true (by decide +kernel)), (sign_at_index hs 40 (4,1,6) true (by decide +kernel)), (sign_at_index hs 80 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 5 1 6 8 (by decide) ⟨(sign_at_index hs 15 (0,5,6) true (by decide +kernel)), (sign_at_index hs 79 (5,1,6) true (by decide +kernel)), (sign_at_index hs 80 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 13 (0,5,8) true (by decide +kernel)), (sign_at_index hs 91 (5,1,8) true (by decide +kernel)), (sign_at_index hs 92 (1,0,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 8 1 6 (by decide) ⟨(sign_at_index hs 23 (0,8,6) true (by decide +kernel)), (sign_at_index hs 107 (8,1,6) true (by decide +kernel)), (sign_at_index hs 80 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 9 6 7 (by decide) ⟨(sign_at_index hs 0 (0,9,7) true (by decide +kernel)), (sign_at_index hs 27 (9,6,7) true (by decide +kernel)), (sign_at_index hs 49 (6,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 6) (V 9)] at hf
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
        0 2 9 6 7 (by decide) ⟨(sign_at_index hs 81 (0,2,7) true (by decide +kernel)), (sign_at_index hs 1 (2,9,7) true (by decide +kernel)), (sign_at_index hs 27 (9,6,7) true (by decide +kernel)), (sign_at_index hs 49 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 0 2 9 (by decide) (by decide) (by decide), eval_det_at .mixed 0 9 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 1 6 7 (by decide) ⟨(sign_at_index hs 82 (2,3,7) true (by decide +kernel)), (sign_at_index hs 100 (3,1,7) true (by decide +kernel)), (sign_at_index hs 52 (1,6,7) true (by decide +kernel)), (sign_at_index hs 50 (6,2,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 2 3 1 (by decide) (by decide) (by decide), eval_det_at .mixed 2 1 6 (by decide) (by decide) (by decide)]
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
  · exact triangleFactor_nonneg p .mixed 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 63 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 4 6 (by decide) (by decide) (by decide) true (sign_at_index hs 16 (0,4,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 80 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 49 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 23 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 0 (0,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 66 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 82 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 105 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 106 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 50 (2,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 5 (2,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 1 (2,7,9) false (by decide +kernel))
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
  · exact triangleFactor_nonneg p .mixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 90 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 96 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 11 (4,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 35 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 26 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 107 (1,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 33 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 6 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 27 (6,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 7 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 29 (7,8,9) false (by decide +kernel))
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
