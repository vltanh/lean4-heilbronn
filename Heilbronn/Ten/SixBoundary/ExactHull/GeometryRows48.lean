module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData08
public import Heilbronn.Ten.SixBoundary.ExactHull.Tables48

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

theorem geometryN0673 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0673) : False := by
  have p := q.lower
  have hB : InTriangle (X 1) (b,0) (c,0) (X 0) := ⟨(sign_at_index hs 86 (2,3,7) true (by decide +kernel)), (sign_at_index hs 55 (3,6,7) true (by decide +kernel)), (sign_at_index hs 54 (6,2,7) true (by decide +kernel))⟩
  have hbox := q.narrow_box hP hQ hB
  obtain ⟨hfloor,hratio,hratio',-⟩ := p.narrow_constraints hP hB
  have hsums := q.diagonal_sums .narrow (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0673_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsN0673, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 5 1 6 8 (by decide) ⟨(sign_at_index hs 19 (0,5,6) true (by decide +kernel)), (sign_at_index hs 83 (5,1,6) true (by decide +kernel)), (sign_at_index hs 84 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 17 (0,5,8) true (by decide +kernel)), (sign_at_index hs 95 (5,1,8) true (by decide +kernel)), (sign_at_index hs 96 (1,0,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 7 9 (by decide) ⟨(sign_at_index hs 100 (4,5,9) true (by decide +kernel)), (sign_at_index hs 7 (5,7,9) true (by decide +kernel)), (sign_at_index hs 6 (7,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 4 5 7 (by decide) (by decide) (by decide)]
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
        0 2 3 6 7 (by decide) ⟨(sign_at_index hs 85 (0,2,7) true (by decide +kernel)), (sign_at_index hs 86 (2,3,7) true (by decide +kernel)), (sign_at_index hs 55 (3,6,7) true (by decide +kernel)), (sign_at_index hs 53 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 0 2 3 (by decide) (by decide) (by decide), eval_det_at .narrow 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 3 4 5 7 9 (by decide) ⟨(sign_at_index hs 69 (2,3,4) true (by decide +kernel)), (sign_at_index hs 75 (3,4,5) true (by decide +kernel)), (sign_at_index hs 72 (4,5,2) true (by decide +kernel)), (sign_at_index hs 70 (5,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 86 (2,3,7) true (by decide +kernel)), (sign_at_index hs 87 (3,4,7) true (by decide +kernel)), (sign_at_index hs 88 (4,5,7) true (by decide +kernel)), (sign_at_index hs 2 (5,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 98 (2,3,9) true (by decide +kernel)), (sign_at_index hs 99 (3,4,9) true (by decide +kernel)), (sign_at_index hs 100 (4,5,9) true (by decide +kernel)), (sign_at_index hs 0 (5,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 2 3 4 (by decide) (by decide) (by decide), eval_det_at .narrow 2 4 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 9 8 (by decide) ⟨(sign_at_index hs 94 (4,5,8) true (by decide +kernel)), (sign_at_index hs 95 (5,1,8) true (by decide +kernel)), (sign_at_index hs 35 (1,9,8) true (by decide +kernel)), (sign_at_index hs 37 (9,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 4 5 1 (by decide) (by decide) (by decide), eval_det_at .narrow 4 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := q.lower_area_bound
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hratio'
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hratio
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 59 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 85 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 108 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 66 (0,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 67 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 84 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 86 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 74 (2,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 5 7 (by decide) (by decide) (by decide) false (sign_at_index hs 2 (2,5,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 5 9 (by decide) (by decide) (by decide) false (sign_at_index hs 0 (2,5,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 109 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 54 (2,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 5 (2,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 75 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 55 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 118 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 100 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 15 (4,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 6 (4,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 7 (5,7,9) true (by decide +kernel))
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

theorem geometryN0674 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0674) : False := by
  have p := q.lower
  have hB : InTriangle (X 1) (b,0) (c,0) (X 0) := ⟨(sign_at_index hs 83 (2,3,7) true (by decide +kernel)), (sign_at_index hs 52 (3,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,2,7) true (by decide +kernel))⟩
  have hbox := q.narrow_box hP hQ hB
  obtain ⟨hfloor,hratio,hratio',-⟩ := p.narrow_constraints hP hB
  have hsums := q.diagonal_sums .narrow (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0674_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsN0674, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 6 7 (by decide) ⟨(sign_at_index hs 83 (2,3,7) true (by decide +kernel)), (sign_at_index hs 52 (3,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 9 7 (by decide) ⟨(sign_at_index hs 83 (2,3,7) true (by decide +kernel)), (sign_at_index hs 115 (3,9,7) true (by decide +kernel)), (sign_at_index hs 2 (9,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        5 1 7 8 9 (by decide) ⟨(sign_at_index hs 92 (5,1,8) true (by decide +kernel)), (sign_at_index hs 112 (1,7,8) true (by decide +kernel)), (sign_at_index hs 8 (7,5,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 98 (5,1,9) true (by decide +kernel)), (sign_at_index hs 114 (1,7,9) true (by decide +kernel)), (sign_at_index hs 4 (7,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 5 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 8 7 9 (by decide) ⟨(sign_at_index hs 35 (5,8,9) true (by decide +kernel)), (sign_at_index hs 28 (8,7,9) true (by decide +kernel)), (sign_at_index hs 4 (7,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 5 7 8 (by decide) (by decide) (by decide)]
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
        0 2 3 6 7 (by decide) ⟨(sign_at_index hs 82 (0,2,7) true (by decide +kernel)), (sign_at_index hs 83 (2,3,7) true (by decide +kernel)), (sign_at_index hs 52 (3,6,7) true (by decide +kernel)), (sign_at_index hs 50 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 0 2 3 (by decide) (by decide) (by decide), eval_det_at .narrow 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 7 1 6 (by decide) ⟨(sign_at_index hs 76 (0,2,6) true (by decide +kernel)), (sign_at_index hs 51 (2,7,6) true (by decide +kernel)), (sign_at_index hs 53 (7,1,6) true (by decide +kernel)), (sign_at_index hs 81 (1,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 0 2 7 (by decide) (by decide) (by decide), eval_det_at .narrow 0 7 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 3 4 8 7 9 (by decide) ⟨(sign_at_index hs 60 (0,3,4) true (by decide +kernel)), (sign_at_index hs 90 (3,4,8) true (by decide +kernel)), (sign_at_index hs 15 (4,8,0) true (by decide +kernel)), (sign_at_index hs 47 (8,0,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 105 (0,3,7) true (by decide +kernel)), (sign_at_index hs 84 (3,4,7) true (by decide +kernel)), (sign_at_index hs 7 (4,8,7) true (by decide +kernel)), (sign_at_index hs 5 (8,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 46 (0,3,9) true (by decide +kernel)), (sign_at_index hs 96 (3,4,9) true (by decide +kernel)), (sign_at_index hs 34 (4,8,9) true (by decide +kernel)), (sign_at_index hs 31 (8,0,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 0 3 4 (by decide) (by decide) (by decide), eval_det_at .narrow 0 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        3 5 1 7 8 9 (by decide) ⟨(sign_at_index hs 74 (3,5,1) true (by decide +kernel)), (sign_at_index hs 86 (5,1,7) true (by decide +kernel)), (sign_at_index hs 101 (1,7,3) true (by decide +kernel)), (sign_at_index hs 44 (7,3,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 19 (3,5,8) true (by decide +kernel)), (sign_at_index hs 92 (5,1,8) true (by decide +kernel)), (sign_at_index hs 112 (1,7,8) true (by decide +kernel)), (sign_at_index hs 113 (7,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (3,5,9) true (by decide +kernel)), (sign_at_index hs 98 (5,1,9) true (by decide +kernel)), (sign_at_index hs 114 (1,7,9) true (by decide +kernel)), (sign_at_index hs 115 (7,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 3 5 1 (by decide) (by decide) (by decide), eval_det_at .narrow 3 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 9 8 (by decide) ⟨(sign_at_index hs 91 (4,5,8) true (by decide +kernel)), (sign_at_index hs 92 (5,1,8) true (by decide +kernel)), (sign_at_index hs 32 (1,9,8) true (by decide +kernel)), (sign_at_index hs 34 (9,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 4 5 1 (by decide) (by decide) (by decide), eval_det_at .narrow 4 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        5 1 6 7 8 9 (by decide) ⟨(sign_at_index hs 80 (5,1,6) true (by decide +kernel)), (sign_at_index hs 53 (1,6,7) true (by decide +kernel)), (sign_at_index hs 55 (6,7,5) true (by decide +kernel)), (sign_at_index hs 86 (7,5,1) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 92 (5,1,8) true (by decide +kernel)), (sign_at_index hs 108 (1,6,8) true (by decide +kernel)), (sign_at_index hs 37 (6,7,8) true (by decide +kernel)), (sign_at_index hs 8 (7,5,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 98 (5,1,9) true (by decide +kernel)), (sign_at_index hs 110 (1,6,9) true (by decide +kernel)), (sign_at_index hs 36 (6,7,9) true (by decide +kernel)), (sign_at_index hs 4 (7,5,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 5 1 6 (by decide) (by decide) (by decide), eval_det_at .narrow 5 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := q.upper_area_bound
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hratio'
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hratio
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 56 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 2 4 (by decide) (by decide) (by decide) true (sign_at_index hs 57 (0,2,4) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 82 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 105 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 63 (0,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 64 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 81 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 24 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 31 (0,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 67 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 83 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 106 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 1 8 (by decide) (by decide) (by decide) false (sign_at_index hs 43 (2,1,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 25 (2,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 6 (2,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 2 (2,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 30 (2,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 0 (3,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 103 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 52 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 113 (3,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 115 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 33 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 91 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 1 9 (by decide) (by decide) (by decide) true (sign_at_index hs 9 (4,1,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 12 (4,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 3 (4,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 34 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 27 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (5,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 35 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 1 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 112 (1,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 32 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 6 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 36 (6,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 7 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 28 (7,8,9) false (by decide +kernel))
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

theorem geometryN0675 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0675) : False := by
  have p := q.lower
  have hB : InTriangle (X 1) (b,0) (c,0) (X 0) := ⟨(sign_at_index hs 86 (2,3,7) true (by decide +kernel)), (sign_at_index hs 55 (3,6,7) true (by decide +kernel)), (sign_at_index hs 54 (6,2,7) true (by decide +kernel))⟩
  have hbox := q.narrow_box hP hQ hB
  obtain ⟨hfloor,hratio,hratio',-⟩ := p.narrow_constraints hP hB
  have hsums := q.diagonal_sums .narrow (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0675_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsN0675, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 6 (by decide) ⟨(sign_at_index hs 20 (0,4,6) true (by decide +kernel)), (sign_at_index hs 44 (4,1,6) true (by decide +kernel)), (sign_at_index hs 84 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 8 7 (by decide) ⟨(sign_at_index hs 86 (2,3,7) true (by decide +kernel)), (sign_at_index hs 116 (3,8,7) true (by decide +kernel)), (sign_at_index hs 9 (8,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 3 8 (by decide) (by decide) (by decide)]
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
        0 2 3 9 7 (by decide) ⟨(sign_at_index hs 85 (0,2,7) true (by decide +kernel)), (sign_at_index hs 86 (2,3,7) true (by decide +kernel)), (sign_at_index hs 118 (3,9,7) true (by decide +kernel)), (sign_at_index hs 4 (9,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 0 2 3 (by decide) (by decide) (by decide), eval_det_at .narrow 0 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 8 6 7 (by decide) ⟨(sign_at_index hs 86 (2,3,7) true (by decide +kernel)), (sign_at_index hs 116 (3,8,7) true (by decide +kernel)), (sign_at_index hs 40 (8,6,7) true (by decide +kernel)), (sign_at_index hs 54 (6,2,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 2 3 8 (by decide) (by decide) (by decide), eval_det_at .narrow 2 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 9 8 (by decide) ⟨(sign_at_index hs 94 (4,5,8) true (by decide +kernel)), (sign_at_index hs 95 (5,1,8) true (by decide +kernel)), (sign_at_index hs 35 (1,9,8) true (by decide +kernel)), (sign_at_index hs 37 (9,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 4 5 1 (by decide) (by decide) (by decide), eval_det_at .narrow 4 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hratio'
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hratio
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 59 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 85 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 4 7 (by decide) (by decide) (by decide) false (sign_at_index hs 3 (0,4,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 84 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 27 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 8 (0,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 4 (0,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 70 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 86 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 109 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 110 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 54 (2,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 28 (2,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 9 (2,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 5 (2,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 99 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 104 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 55 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 6 (4,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 37 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 95 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 38 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 35 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 6 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 40 (6,7,8) true (by decide +kernel))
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

theorem geometryN0676 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0676) : False := by
  have p := q.lower
  have hB : InTriangle (X 1) (b,0) (c,0) (X 0) := ⟨(sign_at_index hs 86 (2,3,7) true (by decide +kernel)), (sign_at_index hs 55 (3,6,7) true (by decide +kernel)), (sign_at_index hs 54 (6,2,7) true (by decide +kernel))⟩
  have hbox := q.narrow_box hP hQ hB
  obtain ⟨-,hratio,hratio',-⟩ := p.narrow_constraints hP hB
  apply N0676_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsN0676, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 5 1 6 8 (by decide) ⟨(sign_at_index hs 19 (0,5,6) true (by decide +kernel)), (sign_at_index hs 83 (5,1,6) true (by decide +kernel)), (sign_at_index hs 84 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 17 (0,5,8) true (by decide +kernel)), (sign_at_index hs 95 (5,1,8) true (by decide +kernel)), (sign_at_index hs 96 (1,0,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 4 6 7 9 (by decide) ⟨(sign_at_index hs 2 (2,4,7) true (by decide +kernel)), (sign_at_index hs 57 (4,6,7) true (by decide +kernel)), (sign_at_index hs 54 (6,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (2,4,9) true (by decide +kernel)), (sign_at_index hs 15 (4,6,9) true (by decide +kernel)), (sign_at_index hs 14 (6,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 7 9 (by decide) ⟨(sign_at_index hs 100 (4,5,9) true (by decide +kernel)), (sign_at_index hs 7 (5,7,9) true (by decide +kernel)), (sign_at_index hs 6 (7,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 4 5 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 1 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 16 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 18 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 2 (by decide)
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
      have hf := hratio'
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hratio
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 59 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 84 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 86 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 74 (2,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 109 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 54 (2,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 1 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 56 (1,6,7) true (by decide +kernel))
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
  exact List.forall_mem_nil _

theorem geometryN0678 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0678) : False := by
  have p := q.lower
  have hB : InTriangle (X 1) (b,0) (c,0) (X 0) := ⟨(sign_at_index hs 82 (2,3,7) true (by decide +kernel)), (sign_at_index hs 51 (3,6,7) true (by decide +kernel)), (sign_at_index hs 50 (6,2,7) true (by decide +kernel))⟩
  have hbox := q.narrow_box hP hQ hB
  obtain ⟨hfloor,hratio,hratio',-⟩ := p.narrow_constraints hP hB
  have hsums := q.diagonal_sums .narrow (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0678_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsN0678, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 8 1 6 (by decide) ⟨(sign_at_index hs 23 (0,8,6) true (by decide +kernel)), (sign_at_index hs 107 (8,1,6) true (by decide +kernel)), (sign_at_index hs 80 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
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
        0 3 8 6 7 (by decide) ⟨(sign_at_index hs 104 (0,3,7) true (by decide +kernel)), (sign_at_index hs 112 (3,8,7) true (by decide +kernel)), (sign_at_index hs 36 (8,6,7) true (by decide +kernel)), (sign_at_index hs 49 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 0 3 8 (by decide) (by decide) (by decide), eval_det_at .narrow 0 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 3 9 6 7 (by decide) ⟨(sign_at_index hs 104 (0,3,7) true (by decide +kernel)), (sign_at_index hs 114 (3,9,7) true (by decide +kernel)), (sign_at_index hs 35 (9,6,7) true (by decide +kernel)), (sign_at_index hs 49 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 0 3 9 (by decide) (by decide) (by decide), eval_det_at .narrow 0 9 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 9 6 7 (by decide) ⟨(sign_at_index hs 82 (2,3,7) true (by decide +kernel)), (sign_at_index hs 114 (3,9,7) true (by decide +kernel)), (sign_at_index hs 35 (9,6,7) true (by decide +kernel)), (sign_at_index hs 50 (6,2,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 2 3 9 (by decide) (by decide) (by decide), eval_det_at .narrow 2 9 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hratio'
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hratio
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 55 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 103 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 80 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 49 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 23 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 0 (0,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 66 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 3 9 (by decide) (by decide) (by decide) true (sign_at_index hs 94 (2,3,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 68 (2,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 105 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 106 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 50 (2,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 5 (2,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 95 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 1 8 (by decide) (by decide) (by decide) false (sign_at_index hs 101 (3,1,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 51 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 32 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 3 (5,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 1 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 107 (1,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 7 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 27 (7,8,9) false (by decide +kernel))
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

theorem geometryN0681 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0681) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0681_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0681, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 6 (by decide) ⟨(sign_at_index hs 15 (0,4,6) true (by decide +kernel)), (sign_at_index hs 39 (4,1,6) true (by decide +kernel)), (sign_at_index hs 79 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 7 1 6 (by decide) ⟨(sign_at_index hs 48 (0,7,6) true (by decide +kernel)), (sign_at_index hs 51 (7,1,6) true (by decide +kernel)), (sign_at_index hs 79 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 7)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 6 7 (by decide) ⟨(sign_at_index hs 81 (2,3,7) true (by decide +kernel)), (sign_at_index hs 50 (3,6,7) true (by decide +kernel)), (sign_at_index hs 49 (6,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 8 6 7 (by decide) ⟨(sign_at_index hs 4 (2,8,7) true (by decide +kernel)), (sign_at_index hs 35 (8,6,7) true (by decide +kernel)), (sign_at_index hs 49 (6,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 6) (V 8)] at hf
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
        0 2 3 6 7 (by decide) ⟨(sign_at_index hs 80 (0,2,7) true (by decide +kernel)), (sign_at_index hs 81 (2,3,7) true (by decide +kernel)), (sign_at_index hs 50 (3,6,7) true (by decide +kernel)), (sign_at_index hs 48 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 3 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 8 6 7 (by decide) ⟨(sign_at_index hs 80 (0,2,7) true (by decide +kernel)), (sign_at_index hs 4 (2,8,7) true (by decide +kernel)), (sign_at_index hs 35 (8,6,7) true (by decide +kernel)), (sign_at_index hs 48 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 8 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 5 8 6 7 (by decide) ⟨(sign_at_index hs 1 (2,5,7) true (by decide +kernel)), (sign_at_index hs 6 (5,8,7) true (by decide +kernel)), (sign_at_index hs 35 (8,6,7) true (by decide +kernel)), (sign_at_index hs 49 (6,2,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 2 5 8 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 8 9 (by decide) ⟨(sign_at_index hs 94 (3,4,9) true (by decide +kernel)), (sign_at_index hs 95 (4,5,9) true (by decide +kernel)), (sign_at_index hs 33 (5,8,9) true (by decide +kernel)), (sign_at_index hs 31 (8,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 4 5 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 5 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 6 7 9 (by decide) ⟨(sign_at_index hs 94 (3,4,9) true (by decide +kernel)), (sign_at_index hs 10 (4,6,9) true (by decide +kernel)), (sign_at_index hs 34 (6,7,9) true (by decide +kernel)), (sign_at_index hs 113 (7,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 4 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 6 7 (by decide) (by decide) (by decide)]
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
      rw [eval_det_at .weakMixed 0 2 8 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 8 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 6 7 (by decide) (by decide) (by decide), eval_det_at .weakMixed 8 6 7 (by decide) (by decide) (by decide)]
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
      rw [eval_det_at .weakMixed 0 2 8 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 8 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 6 7 (by decide) (by decide) (by decide), eval_det_at .weakMixed 1 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 0 2 8 1 6 7 (by decide)
        ⟨(sign_at_index hs 86 (0,2,8) true (by decide +kernel)), (sign_at_index hs 41 (2,8,1) true (by decide +kernel)), (sign_at_index hs 91 (8,1,0) true (by decide +kernel)), (sign_at_index hs 57 (1,0,2) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 74 (0,2,6) true (by decide +kernel)), (sign_at_index hs 23 (2,8,6) true (by decide +kernel)), (sign_at_index hs 106 (8,1,6) true (by decide +kernel)), (sign_at_index hs 79 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 80 (0,2,7) true (by decide +kernel)), (sign_at_index hs 4 (2,8,7) true (by decide +kernel)), (sign_at_index hs 110 (8,1,7) true (by decide +kernel)), (sign_at_index hs 85 (1,0,7) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 104 (2,1,6) true (by decide +kernel)) (sign_at_index hs 105 (2,1,7) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 22 (0,8,6) true (by decide +kernel)) (sign_at_index hs 3 (0,8,7) false (by decide +kernel)))
      have hg := le_abs_self (sarea (V 2) (V 6) (V 7) - sarea (V 1) (V 6) (V 7))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true, Bool.false_eq_true, ite_false]
      rw [eval_det_at .weakMixed 0 2 8 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 8 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 6 7 (by decide) (by decide) (by decide), eval_det_at .weakMixed 1 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 54 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 80 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 12 (0,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 48 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 22 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 65 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 5 7 (by decide) (by decide) (by decide) true (sign_at_index hs 1 (2,5,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 104 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 105 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 49 (2,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (2,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 70 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 50 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 89 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 90 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 25 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 6 (5,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 106 (1,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 110 (1,7,8) true (by decide +kernel))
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
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

end

end Heilbronn.Ten.SixBoundary.ExactHull
