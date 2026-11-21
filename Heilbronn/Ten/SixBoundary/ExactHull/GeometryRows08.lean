module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData01
public import Heilbronn.Ten.SixBoundary.ExactHull.Tables08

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

theorem geometryN0124 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0124) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  apply N0124_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0124, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 6 1 7 (by decide) ⟨(sign_at_index hs 36 (2,6,7) true (by decide +kernel)), (sign_at_index hs 38 (6,1,7) true (by decide +kernel)), (sign_at_index hs 92 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 6)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 6 8 9 (by decide) ⟨(sign_at_index hs 75 (3,4,8) true (by decide +kernel)), (sign_at_index hs 13 (4,6,8) true (by decide +kernel)), (sign_at_index hs 94 (6,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 81 (3,4,9) true (by decide +kernel)), (sign_at_index hs 5 (4,6,9) true (by decide +kernel)), (sign_at_index hs 96 (6,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 13 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 16 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 18 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 4 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 6 1 7 (by decide) ⟨(sign_at_index hs 67 (0,2,7) true (by decide +kernel)), (sign_at_index hs 36 (2,6,7) true (by decide +kernel)), (sign_at_index hs 38 (6,1,7) true (by decide +kernel)), (sign_at_index hs 72 (1,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 6 (by decide) (by decide) (by decide), eval_det_at .central 0 6 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 36 (2,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 37 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 38 (1,6,7) false (by decide +kernel))
  exact List.forall_mem_nil _

theorem geometryN0125 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0125) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0125_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0125, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 4 1 6 7 (by decide) ⟨(sign_at_index hs 9 (0,4,6) true (by decide +kernel)), (sign_at_index hs 29 (4,1,6) true (by decide +kernel)), (sign_at_index hs 67 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 1 (0,4,7) true (by decide +kernel)), (sign_at_index hs 28 (4,1,7) true (by decide +kernel)), (sign_at_index hs 73 (1,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 8 1 6 7 (by decide) ⟨(sign_at_index hs 12 (0,8,6) true (by decide +kernel)), (sign_at_index hs 94 (8,1,6) true (by decide +kernel)), (sign_at_index hs 67 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 11 (0,8,7) true (by decide +kernel)), (sign_at_index hs 98 (8,1,7) true (by decide +kernel)), (sign_at_index hs 73 (1,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 9 1 6 7 (by decide) ⟨(sign_at_index hs 8 (0,9,6) true (by decide +kernel)), (sign_at_index hs 96 (9,1,6) true (by decide +kernel)), (sign_at_index hs 67 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 5 (0,9,7) true (by decide +kernel)), (sign_at_index hs 100 (9,1,7) true (by decide +kernel)), (sign_at_index hs 73 (1,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 8 7 6 (by decide) ⟨(sign_at_index hs 12 (0,8,6) true (by decide +kernel)), (sign_at_index hs 27 (8,7,6) true (by decide +kernel)), (sign_at_index hs 36 (7,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 7 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 7) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 6 1 7 (by decide) ⟨(sign_at_index hs 37 (2,6,7) true (by decide +kernel)), (sign_at_index hs 39 (6,1,7) true (by decide +kernel)), (sign_at_index hs 93 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 6)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 8 1 6 7 (by decide) ⟨(sign_at_index hs 13 (2,8,6) true (by decide +kernel)), (sign_at_index hs 94 (8,1,6) true (by decide +kernel)), (sign_at_index hs 92 (1,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 10 (2,8,7) true (by decide +kernel)), (sign_at_index hs 98 (8,1,7) true (by decide +kernel)), (sign_at_index hs 93 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 9 1 6 7 (by decide) ⟨(sign_at_index hs 6 (2,9,6) true (by decide +kernel)), (sign_at_index hs 96 (9,1,6) true (by decide +kernel)), (sign_at_index hs 92 (1,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 4 (2,9,7) true (by decide +kernel)), (sign_at_index hs 100 (9,1,7) true (by decide +kernel)), (sign_at_index hs 93 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 8 7 6 (by decide) ⟨(sign_at_index hs 13 (2,8,6) true (by decide +kernel)), (sign_at_index hs 27 (8,7,6) true (by decide +kernel)), (sign_at_index hs 37 (7,2,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 7 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 7) (V 8)] at hf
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
  · exact boxFactor_nonneg hbox 27 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 3 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 4 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 8 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 9 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 6 1 7 (by decide) ⟨(sign_at_index hs 68 (0,2,7) true (by decide +kernel)), (sign_at_index hs 37 (2,6,7) true (by decide +kernel)), (sign_at_index hs 39 (6,1,7) true (by decide +kernel)), (sign_at_index hs 73 (1,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 6 (by decide) (by decide) (by decide), eval_det_at .central 0 6 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := three_quad_cost p 0 4 5 1 6 7 8 (by decide)
        ⟨(sign_at_index hs 49 (0,4,5) true (by decide +kernel)), (sign_at_index hs 61 (4,5,1) true (by decide +kernel)), (sign_at_index hs 51 (5,1,0) true (by decide +kernel)), (sign_at_index hs 50 (1,0,4) true (by decide +kernel))⟩ ⟨(sign_at_index hs 9 (0,4,6) true (by decide +kernel)), (sign_at_index hs 65 (4,5,6) true (by decide +kernel)), (sign_at_index hs 66 (5,1,6) true (by decide +kernel)), (sign_at_index hs 67 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 1 (0,4,7) true (by decide +kernel)), (sign_at_index hs 71 (4,5,7) true (by decide +kernel)), (sign_at_index hs 72 (5,1,7) true (by decide +kernel)), (sign_at_index hs 73 (1,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 3 (0,4,8) true (by decide +kernel)), (sign_at_index hs 77 (4,5,8) true (by decide +kernel)), (sign_at_index hs 78 (5,1,8) true (by decide +kernel)), (sign_at_index hs 79 (1,0,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 4 5 (by decide) (by decide) (by decide), eval_det_at .central 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 8 6 9 (by decide) ⟨(sign_at_index hs 81 (2,3,9) true (by decide +kernel)), (sign_at_index hs 23 (3,8,9) true (by decide +kernel)), (sign_at_index hs 21 (8,6,9) true (by decide +kernel)), (sign_at_index hs 6 (6,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 3 8 (by decide) (by decide) (by decide), eval_det_at .central 2 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        3 4 5 6 8 9 (by decide) ⟨(sign_at_index hs 58 (3,4,5) true (by decide +kernel)), (sign_at_index hs 65 (4,5,6) true (by decide +kernel)), (sign_at_index hs 33 (5,6,3) true (by decide +kernel)), (sign_at_index hs 64 (6,3,4) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 76 (3,4,8) true (by decide +kernel)), (sign_at_index hs 77 (4,5,8) true (by decide +kernel)), (sign_at_index hs 15 (5,6,8) true (by decide +kernel)), (sign_at_index hs 95 (6,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 82 (3,4,9) true (by decide +kernel)), (sign_at_index hs 83 (4,5,9) true (by decide +kernel)), (sign_at_index hs 17 (5,6,9) true (by decide +kernel)), (sign_at_index hs 97 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 8 6 9 (by decide) ⟨(sign_at_index hs 82 (3,4,9) true (by decide +kernel)), (sign_at_index hs 24 (4,8,9) true (by decide +kernel)), (sign_at_index hs 21 (8,6,9) true (by decide +kernel)), (sign_at_index hs 97 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 8 (by decide) (by decide) (by decide), eval_det_at .central 3 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 8 7 6 9 (by decide) ⟨(sign_at_index hs 23 (3,8,9) true (by decide +kernel)), (sign_at_index hs 20 (8,7,9) true (by decide +kernel)), (sign_at_index hs 26 (7,6,9) true (by decide +kernel)), (sign_at_index hs 97 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 8 7 (by decide) (by decide) (by decide), eval_det_at .central 3 7 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := q.upper_area_bound
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 42 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 68 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 6 (by decide) (by decide) (by decide) true (sign_at_index hs 9 (0,4,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 3 (0,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 36 (0,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 12 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 53 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 4 6 (by decide) (by decide) (by decide) true (sign_at_index hs 7 (2,4,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 2 (2,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 93 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 37 (2,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 82 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 86 (3,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 87 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 89 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 38 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 23 (3,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 77 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 40 (4,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 14 (4,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 24 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 66 (5,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 78 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 25 (5,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 39 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 94 (1,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 98 (1,7,8) true (by decide +kernel))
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

theorem geometryN0128 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0128) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0128_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0128, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 3 7 6 (by decide) ⟨(sign_at_index hs 80 (0,3,6) true (by decide +kernel)), (sign_at_index hs 28 (3,7,6) true (by decide +kernel)), (sign_at_index hs 26 (7,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 7 6 (by decide) ⟨(sign_at_index hs 53 (2,3,6) true (by decide +kernel)), (sign_at_index hs 28 (3,7,6) true (by decide +kernel)), (sign_at_index hs 27 (7,2,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        5 1 7 8 9 (by decide) ⟨(sign_at_index hs 68 (5,1,8) true (by decide +kernel)), (sign_at_index hs 88 (1,7,8) true (by decide +kernel)), (sign_at_index hs 2 (7,5,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 74 (5,1,9) true (by decide +kernel)), (sign_at_index hs 90 (1,7,9) true (by decide +kernel)), (sign_at_index hs 0 (7,5,9) true (by decide +kernel))⟩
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
  · exact boxFactor_nonneg hbox 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 16 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 17 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 18 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 19 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 3 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 8 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 9 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 7 6 (by decide) ⟨(sign_at_index hs 52 (0,2,6) true (by decide +kernel)), (sign_at_index hs 53 (2,3,6) true (by decide +kernel)), (sign_at_index hs 28 (3,7,6) true (by decide +kernel)), (sign_at_index hs 26 (7,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 80 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 26 (0,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 43 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 27 (2,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 28 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 29 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0137 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0137) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0137_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0137, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 7 8 9 (by decide) ⟨(sign_at_index hs 78 (3,4,8) true (by decide +kernel)), (sign_at_index hs 8 (4,7,8) true (by decide +kernel)), (sign_at_index hs 101 (7,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 84 (3,4,9) true (by decide +kernel)), (sign_at_index hs 3 (4,7,9) true (by decide +kernel)), (sign_at_index hs 103 (7,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        4 7 6 8 9 (by decide) ⟨(sign_at_index hs 8 (4,7,8) true (by decide +kernel)), (sign_at_index hs 29 (7,6,8) true (by decide +kernel)), (sign_at_index hs 14 (6,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 3 (4,7,9) true (by decide +kernel)), (sign_at_index hs 28 (7,6,9) true (by decide +kernel)), (sign_at_index hs 18 (6,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 4) (V 6) (V 7)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        5 7 6 8 9 (by decide) ⟨(sign_at_index hs 9 (5,7,8) true (by decide +kernel)), (sign_at_index hs 29 (7,6,8) true (by decide +kernel)), (sign_at_index hs 15 (6,5,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 2 (5,7,9) true (by decide +kernel)), (sign_at_index hs 28 (7,6,9) true (by decide +kernel)), (sign_at_index hs 17 (6,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 5) (V 6) (V 7)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 13 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 16 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 17 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 18 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 19 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 9 (by decide)
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 6 (by decide) (by decide) (by decide) true (sign_at_index hs 66 (3,4,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 40 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 41 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0138 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0138) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0138_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0138, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        5 7 6 8 9 (by decide) ⟨(sign_at_index hs 10 (5,7,8) true (by decide +kernel)), (sign_at_index hs 30 (7,6,8) true (by decide +kernel)), (sign_at_index hs 16 (6,5,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 6 (5,7,9) true (by decide +kernel)), (sign_at_index hs 29 (7,6,9) true (by decide +kernel)), (sign_at_index hs 18 (6,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 5) (V 6) (V 7)] at hf
      linarith only [hf]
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
  · exact boxFactor_nonneg hbox 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 61 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 41 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 42 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0140 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0140) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0140_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0140, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 7 (by decide) ⟨(sign_at_index hs 14 (0,4,7) true (by decide +kernel)), (sign_at_index hs 39 (4,1,7) true (by decide +kernel)), (sign_at_index hs 84 (1,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 47 (0,6,7) true (by decide +kernel)) (sign_at_index hs 50 (1,6,7) false (by decide +kernel))
      change _ ≤ (X 0).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 8 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 15 (0,8,7) true (by decide +kernel)) (sign_at_index hs 109 (1,8,7) false (by decide +kernel))
      change _ ≤ (X 2).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 1 (0,9,7) true (by decide +kernel)) (sign_at_index hs 111 (1,9,7) false (by decide +kernel))
      change _ ≤ (X 3).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (sign_at_index hs 48 (2,6,7) true (by decide +kernel)) (sign_at_index hs 49 (3,6,7) false (by decide +kernel))
      change _ ≤ (X 1).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (sign_at_index hs 22 (2,6,8) true (by decide +kernel)) (sign_at_index hs 106 (3,6,8) false (by decide +kernel))
      change _ ≤ (X 2).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (sign_at_index hs 19 (2,6,9) true (by decide +kernel)) (sign_at_index hs 108 (3,6,9) false (by decide +kernel))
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
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 8 7 6 9 (by decide) ⟨(sign_at_index hs 34 (3,8,9) true (by decide +kernel)), (sign_at_index hs 25 (8,7,9) true (by decide +kernel)), (sign_at_index hs 37 (7,6,9) true (by decide +kernel)), (sign_at_index hs 108 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 8 7 (by decide) (by decide) (by decide), eval_det_at .central 3 7 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 9 8 (by decide) ⟨(sign_at_index hs 88 (4,5,8) true (by decide +kernel)), (sign_at_index hs 89 (5,1,8) true (by decide +kernel)), (sign_at_index hs 33 (1,9,8) true (by decide +kernel)), (sign_at_index hs 35 (9,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 1 (by decide) (by decide) (by decide), eval_det_at .central 4 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 1 7 9 8 (by decide) ⟨(sign_at_index hs 89 (5,1,8) true (by decide +kernel)), (sign_at_index hs 109 (1,7,8) true (by decide +kernel)), (sign_at_index hs 25 (7,9,8) true (by decide +kernel)), (sign_at_index hs 36 (9,5,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide), eval_det_at .central 5 7 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        1 7 6 8 9 (by decide) ⟨(sign_at_index hs 111 (1,7,9) true (by decide +kernel)), (sign_at_index hs 37 (7,6,9) true (by decide +kernel)), (sign_at_index hs 30 (6,8,9) true (by decide +kernel)), (sign_at_index hs 33 (8,1,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 1 7 6 (by decide) (by decide) (by decide), eval_det_at .central 1 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 73 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 79 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 101 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 15 (0,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 1 (0,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 64 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 5 (2,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 104 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 69 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 100 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 49 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 108 (3,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 88 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 94 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 17 (4,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 3 (4,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 89 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 24 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 26 (5,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 18 (5,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 50 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 107 (1,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 109 (1,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 111 (1,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 33 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 6 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 30 (6,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 7 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 25 (7,8,9) false (by decide +kernel))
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

end

end Heilbronn.Ten.SixBoundary.ExactHull
