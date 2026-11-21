module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData02
public import Heilbronn.Ten.SixBoundary.ExactHull.Tables20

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

theorem geometryN0304 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0304) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0304_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0304, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 6 (by decide) ⟨(sign_at_index hs 57 (2,3,6) true (by decide +kernel)), (sign_at_index hs 27 (3,5,6) true (by decide +kernel)), (sign_at_index hs 3 (5,2,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 1 7 6 (by decide) ⟨(sign_at_index hs 80 (3,1,6) true (by decide +kernel)), (sign_at_index hs 33 (1,7,6) true (by decide +kernel)), (sign_at_index hs 32 (7,3,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 6 8 (by decide) ⟨(sign_at_index hs 71 (4,5,8) true (by decide +kernel)), (sign_at_index hs 11 (5,6,8) true (by decide +kernel)), (sign_at_index hs 10 (6,4,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        4 1 6 8 9 (by decide) ⟨(sign_at_index hs 17 (4,1,8) true (by decide +kernel)), (sign_at_index hs 88 (1,6,8) true (by decide +kernel)), (sign_at_index hs 10 (6,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 16 (4,1,9) true (by decide +kernel)), (sign_at_index hs 90 (1,6,9) true (by decide +kernel)), (sign_at_index hs 7 (6,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 1 6 (by decide) (by decide) (by decide)]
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
        3 4 5 7 6 8 (by decide) ⟨(sign_at_index hs 52 (3,4,5) true (by decide +kernel)), (sign_at_index hs 65 (4,5,7) true (by decide +kernel)), (sign_at_index hs 26 (5,7,3) true (by decide +kernel)), (sign_at_index hs 64 (7,3,4) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 58 (3,4,6) true (by decide +kernel)), (sign_at_index hs 59 (4,5,6) true (by decide +kernel)), (sign_at_index hs 35 (5,7,6) true (by decide +kernel)), (sign_at_index hs 32 (7,3,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 70 (3,4,8) true (by decide +kernel)), (sign_at_index hs 71 (4,5,8) true (by decide +kernel)), (sign_at_index hs 6 (5,7,8) true (by decide +kernel)), (sign_at_index hs 93 (7,3,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 7 6 8 (by decide) ⟨(sign_at_index hs 71 (4,5,8) true (by decide +kernel)), (sign_at_index hs 6 (5,7,8) true (by decide +kernel)), (sign_at_index hs 15 (7,6,8) true (by decide +kernel)), (sign_at_index hs 10 (6,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 7 (by decide) (by decide) (by decide), eval_det_at .central 4 7 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 1 (by decide) (by decide) (by decide) true (sign_at_index hs 39 (0,2,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 62 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 84 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 85 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 44 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 30 (0,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 87 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 31 (2,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 80 (3,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 32 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 55 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 71 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 10 (4,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 11 (5,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 33 (1,6,7) false (by decide +kernel))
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
  exact List.forall_mem_nil _

theorem geometryN0305 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0305) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0305_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0305, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 1 7 6 (by decide) ⟨(sign_at_index hs 78 (3,1,6) true (by decide +kernel)), (sign_at_index hs 31 (1,7,6) true (by decide +kernel)), (sign_at_index hs 30 (7,3,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 9 7 6 (by decide) ⟨(sign_at_index hs 89 (3,9,6) true (by decide +kernel)), (sign_at_index hs 12 (9,7,6) true (by decide +kernel)), (sign_at_index hs 30 (7,3,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 7 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 3) (V 7) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        4 1 6 8 9 (by decide) ⟨(sign_at_index hs 15 (4,1,8) true (by decide +kernel)), (sign_at_index hs 86 (1,6,8) true (by decide +kernel)), (sign_at_index hs 8 (6,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 14 (4,1,9) true (by decide +kernel)), (sign_at_index hs 88 (1,6,9) true (by decide +kernel)), (sign_at_index hs 5 (6,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        5 1 6 8 9 (by decide) ⟨(sign_at_index hs 70 (5,1,8) true (by decide +kernel)), (sign_at_index hs 86 (1,6,8) true (by decide +kernel)), (sign_at_index hs 9 (6,5,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 76 (5,1,9) true (by decide +kernel)), (sign_at_index hs 88 (1,6,9) true (by decide +kernel)), (sign_at_index hs 2 (6,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        1 6 8 9 (by decide) ⟨(sign_at_index hs 88 (1,6,9) true (by decide +kernel)), (sign_at_index hs 11 (6,8,9) true (by decide +kernel)), (sign_at_index hs 16 (8,1,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 1 6 8 (by decide) (by decide) (by decide)]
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
        0 6 8 1 7 9 (by decide) ⟨(sign_at_index hs 6 (0,6,8) true (by decide +kernel)), (sign_at_index hs 86 (6,8,1) true (by decide +kernel)), (sign_at_index hs 71 (8,1,0) true (by decide +kernel)), (sign_at_index hs 59 (1,0,6) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 28 (0,6,7) true (by decide +kernel)), (sign_at_index hs 13 (6,8,7) true (by decide +kernel)), (sign_at_index hs 90 (8,1,7) true (by decide +kernel)), (sign_at_index hs 65 (1,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 1 (0,6,9) true (by decide +kernel)), (sign_at_index hs 11 (6,8,9) true (by decide +kernel)), (sign_at_index hs 16 (8,1,9) true (by decide +kernel)), (sign_at_index hs 77 (1,0,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 6 8 (by decide) (by decide) (by decide), eval_det_at .central 0 8 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := three_quad_cost p 2 3 8 1 6 7 9 (by decide)
        ⟨(sign_at_index hs 67 (2,3,8) true (by decide +kernel)), (sign_at_index hs 80 (3,8,1) true (by decide +kernel)), (sign_at_index hs 23 (8,1,2) true (by decide +kernel)), (sign_at_index hs 46 (1,2,3) true (by decide +kernel))⟩ ⟨(sign_at_index hs 55 (2,3,6) true (by decide +kernel)), (sign_at_index hs 87 (3,8,6) true (by decide +kernel)), (sign_at_index hs 86 (8,1,6) true (by decide +kernel)), (sign_at_index hs 84 (1,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 61 (2,3,7) true (by decide +kernel)), (sign_at_index hs 91 (3,8,7) true (by decide +kernel)), (sign_at_index hs 90 (8,1,7) true (by decide +kernel)), (sign_at_index hs 85 (1,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 73 (2,3,9) true (by decide +kernel)), (sign_at_index hs 17 (3,8,9) true (by decide +kernel)), (sign_at_index hs 16 (8,1,9) true (by decide +kernel)), (sign_at_index hs 22 (1,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 3 8 (by decide) (by decide) (by decide), eval_det_at .central 2 8 1 (by decide) (by decide) (by decide)]
      norm_num [s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := three_quad_cost p 3 4 1 7 6 8 9 (by decide)
        ⟨(sign_at_index hs 51 (3,4,1) true (by decide +kernel)), (sign_at_index hs 20 (4,1,7) true (by decide +kernel)), (sign_at_index hs 79 (1,7,3) true (by decide +kernel)), (sign_at_index hs 62 (7,3,4) true (by decide +kernel))⟩ ⟨(sign_at_index hs 56 (3,4,6) true (by decide +kernel)), (sign_at_index hs 21 (4,1,6) true (by decide +kernel)), (sign_at_index hs 31 (1,7,6) true (by decide +kernel)), (sign_at_index hs 30 (7,3,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 68 (3,4,8) true (by decide +kernel)), (sign_at_index hs 15 (4,1,8) true (by decide +kernel)), (sign_at_index hs 90 (1,7,8) true (by decide +kernel)), (sign_at_index hs 91 (7,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 74 (3,4,9) true (by decide +kernel)), (sign_at_index hs 14 (4,1,9) true (by decide +kernel)), (sign_at_index hs 92 (1,7,9) true (by decide +kernel)), (sign_at_index hs 93 (7,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 1 (by decide) (by decide) (by decide), eval_det_at .central 3 1 7 (by decide) (by decide) (by decide)]
      norm_num [s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 8 1 6 9 (by decide) ⟨(sign_at_index hs 17 (3,8,9) true (by decide +kernel)), (sign_at_index hs 16 (8,1,9) true (by decide +kernel)), (sign_at_index hs 88 (1,6,9) true (by decide +kernel)), (sign_at_index hs 89 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 8 1 (by decide) (by decide) (by decide), eval_det_at .central 3 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        3 8 1 7 6 9 (by decide) ⟨(sign_at_index hs 80 (3,8,1) true (by decide +kernel)), (sign_at_index hs 90 (8,1,7) true (by decide +kernel)), (sign_at_index hs 79 (1,7,3) true (by decide +kernel)), (sign_at_index hs 91 (7,3,8) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 87 (3,8,6) true (by decide +kernel)), (sign_at_index hs 86 (8,1,6) true (by decide +kernel)), (sign_at_index hs 31 (1,7,6) true (by decide +kernel)), (sign_at_index hs 30 (7,3,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 17 (3,8,9) true (by decide +kernel)), (sign_at_index hs 16 (8,1,9) true (by decide +kernel)), (sign_at_index hs 92 (1,7,9) true (by decide +kernel)), (sign_at_index hs 93 (7,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 8 1 (by decide) (by decide) (by decide), eval_det_at .central 3 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 8 9 7 6 (by decide) ⟨(sign_at_index hs 87 (3,8,6) true (by decide +kernel)), (sign_at_index hs 11 (8,9,6) true (by decide +kernel)), (sign_at_index hs 12 (9,7,6) true (by decide +kernel)), (sign_at_index hs 30 (7,3,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 8 9 (by decide) (by decide) (by decide), eval_det_at .central 3 9 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 9 1 7 6 (by decide) ⟨(sign_at_index hs 89 (3,9,6) true (by decide +kernel)), (sign_at_index hs 88 (9,1,6) true (by decide +kernel)), (sign_at_index hs 31 (1,7,6) true (by decide +kernel)), (sign_at_index hs 30 (7,3,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 9 1 (by decide) (by decide) (by decide), eval_det_at .central 3 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        1 7 6 8 9 (by decide) ⟨(sign_at_index hs 92 (1,7,9) true (by decide +kernel)), (sign_at_index hs 12 (7,6,9) true (by decide +kernel)), (sign_at_index hs 11 (6,8,9) true (by decide +kernel)), (sign_at_index hs 16 (8,1,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 1 7 6 (by decide) (by decide) (by decide), eval_det_at .central 1 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_first 3 8 1 7 6 9 (by decide)
        ⟨(sign_at_index hs 80 (3,8,1) true (by decide +kernel)), (sign_at_index hs 90 (8,1,7) true (by decide +kernel)), (sign_at_index hs 79 (1,7,3) true (by decide +kernel)), (sign_at_index hs 91 (7,3,8) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 87 (3,8,6) true (by decide +kernel)), (sign_at_index hs 86 (8,1,6) true (by decide +kernel)), (sign_at_index hs 31 (1,7,6) true (by decide +kernel)), (sign_at_index hs 30 (7,3,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 17 (3,8,9) true (by decide +kernel)), (sign_at_index hs 16 (8,1,9) true (by decide +kernel)), (sign_at_index hs 92 (1,7,9) true (by decide +kernel)), (sign_at_index hs 93 (7,3,9) true (by decide +kernel))⟩
        (mul_neg_of_neg_of_pos (sign_at_index hs 78 (1,3,6) false (by decide +kernel)) (sign_at_index hs 81 (1,3,9) true (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 13 (8,7,6) true (by decide +kernel)) (sign_at_index hs 10 (8,7,9) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 3) (V 6) (V 9) - sarea (V 1) (V 6) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true, Bool.false_eq_true, ite_false]
      rw [eval_det_at .central 3 8 1 (by decide) (by decide) (by decide), eval_det_at .central 3 1 7 (by decide) (by decide) (by decide), eval_det_at .central 3 6 9 (by decide) (by decide) (by decide), eval_det_at .central 1 6 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 3 8 1 7 6 9 (by decide)
        ⟨(sign_at_index hs 80 (3,8,1) true (by decide +kernel)), (sign_at_index hs 90 (8,1,7) true (by decide +kernel)), (sign_at_index hs 79 (1,7,3) true (by decide +kernel)), (sign_at_index hs 91 (7,3,8) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 87 (3,8,6) true (by decide +kernel)), (sign_at_index hs 86 (8,1,6) true (by decide +kernel)), (sign_at_index hs 31 (1,7,6) true (by decide +kernel)), (sign_at_index hs 30 (7,3,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 17 (3,8,9) true (by decide +kernel)), (sign_at_index hs 16 (8,1,9) true (by decide +kernel)), (sign_at_index hs 92 (1,7,9) true (by decide +kernel)), (sign_at_index hs 93 (7,3,9) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 13 (8,7,6) true (by decide +kernel)) (sign_at_index hs 10 (8,7,9) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 78 (3,1,6) true (by decide +kernel)) (sign_at_index hs 81 (3,1,9) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 8) (V 6) (V 9) - sarea (V 7) (V 6) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .central 3 8 1 (by decide) (by decide) (by decide), eval_det_at .central 3 1 7 (by decide) (by decide) (by decide), eval_det_at .central 8 6 9 (by decide) (by decide) (by decide), eval_det_at .central 7 6 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 1 (by decide) (by decide) (by decide) true (sign_at_index hs 37 (0,2,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 54 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 60 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 82 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 83 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 28 (0,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 45 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 55 (2,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 85 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 50 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 78 (3,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 81 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 30 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 89 (3,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 17 (3,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 6 (by decide) (by decide) (by decide) true (sign_at_index hs 57 (4,5,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 69 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 75 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 18 (4,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 9 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 31 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 88 (1,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 16 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 6 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 12 (6,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 6 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 11 (6,8,9) true (by decide +kernel))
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

theorem geometryN0306 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0306) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', hprod⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0306_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0306, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 2 8 6 (by decide) ⟨(sign_at_index hs 57 (0,2,6) true (by decide +kernel)), (sign_at_index hs 10 (2,8,6) true (by decide +kernel)), (sign_at_index hs 9 (8,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 2 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 3 8 6 (by decide) ⟨(sign_at_index hs 85 (0,3,6) true (by decide +kernel)), (sign_at_index hs 90 (3,8,6) true (by decide +kernel)), (sign_at_index hs 9 (8,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 3 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 6 1 7 (by decide) ⟨(sign_at_index hs 32 (2,6,7) true (by decide +kernel)), (sign_at_index hs 34 (6,1,7) true (by decide +kernel)), (sign_at_index hs 88 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 6)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.three_triangle_cost (t := .affine) p.clearance
        2 8 1 6 7 9 (by decide) ⟨(sign_at_index hs 10 (2,8,6) true (by decide +kernel)), (sign_at_index hs 89 (8,1,6) true (by decide +kernel)), (sign_at_index hs 87 (1,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 8 (2,8,7) true (by decide +kernel)), (sign_at_index hs 93 (8,1,7) true (by decide +kernel)), (sign_at_index hs 88 (1,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (2,8,9) true (by decide +kernel)), (sign_at_index hs 19 (8,1,9) true (by decide +kernel)), (sign_at_index hs 25 (1,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 8 7 6 (by decide) ⟨(sign_at_index hs 10 (2,8,6) true (by decide +kernel)), (sign_at_index hs 16 (8,7,6) true (by decide +kernel)), (sign_at_index hs 32 (7,2,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 7 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 7) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 7 6 8 (by decide) ⟨(sign_at_index hs 59 (3,4,6) true (by decide +kernel)), (sign_at_index hs 35 (4,7,6) true (by decide +kernel)), (sign_at_index hs 33 (7,3,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 71 (3,4,8) true (by decide +kernel)), (sign_at_index hs 7 (4,7,8) true (by decide +kernel)), (sign_at_index hs 94 (7,3,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 1 7 6 (by decide) ⟨(sign_at_index hs 81 (3,1,6) true (by decide +kernel)), (sign_at_index hs 34 (1,7,6) true (by decide +kernel)), (sign_at_index hs 33 (7,3,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 8 1 9 (by decide) ⟨(sign_at_index hs 20 (3,8,9) true (by decide +kernel)), (sign_at_index hs 19 (8,1,9) true (by decide +kernel)), (sign_at_index hs 84 (1,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 3) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        1 6 8 9 (by decide) ⟨(sign_at_index hs 91 (1,6,9) true (by decide +kernel)), (sign_at_index hs 14 (6,8,9) true (by decide +kernel)), (sign_at_index hs 19 (8,1,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 1 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        1 7 8 9 (by decide) ⟨(sign_at_index hs 95 (1,7,9) true (by decide +kernel)), (sign_at_index hs 13 (7,8,9) true (by decide +kernel)), (sign_at_index hs 19 (8,1,9) true (by decide +kernel))⟩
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
        0 2 6 1 7 (by decide) ⟨(sign_at_index hs 63 (0,2,7) true (by decide +kernel)), (sign_at_index hs 32 (2,6,7) true (by decide +kernel)), (sign_at_index hs 34 (6,1,7) true (by decide +kernel)), (sign_at_index hs 68 (1,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 6 (by decide) (by decide) (by decide), eval_det_at .central 0 6 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := three_quad_cost p 0 2 8 1 6 7 9 (by decide)
        ⟨(sign_at_index hs 69 (0,2,8) true (by decide +kernel)), (sign_at_index hs 26 (2,8,1) true (by decide +kernel)), (sign_at_index hs 74 (8,1,0) true (by decide +kernel)), (sign_at_index hs 40 (1,0,2) true (by decide +kernel))⟩ ⟨(sign_at_index hs 57 (0,2,6) true (by decide +kernel)), (sign_at_index hs 10 (2,8,6) true (by decide +kernel)), (sign_at_index hs 89 (8,1,6) true (by decide +kernel)), (sign_at_index hs 62 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 63 (0,2,7) true (by decide +kernel)), (sign_at_index hs 8 (2,8,7) true (by decide +kernel)), (sign_at_index hs 93 (8,1,7) true (by decide +kernel)), (sign_at_index hs 68 (1,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 75 (0,2,9) true (by decide +kernel)), (sign_at_index hs 0 (2,8,9) true (by decide +kernel)), (sign_at_index hs 19 (8,1,9) true (by decide +kernel)), (sign_at_index hs 80 (1,0,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 8 (by decide) (by decide) (by decide), eval_det_at .central 0 8 1 (by decide) (by decide) (by decide)]
      norm_num [s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        1 7 6 8 9 (by decide) ⟨(sign_at_index hs 95 (1,7,9) true (by decide +kernel)), (sign_at_index hs 15 (7,6,9) true (by decide +kernel)), (sign_at_index hs 14 (6,8,9) true (by decide +kernel)), (sign_at_index hs 19 (8,1,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 1 7 6 (by decide) (by decide) (by decide), eval_det_at .central 1 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 4 (by decide) (by decide) (by decide) true (sign_at_index hs 38 (0,2,4) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 1 (by decide) (by decide) (by decide) true (sign_at_index hs 40 (0,2,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 63 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 86 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 45 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 6 (by decide) (by decide) (by decide) false (sign_at_index hs 5 (0,4,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 8 (by decide) (by decide) (by decide) false (sign_at_index hs 2 (0,4,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 5 6 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (0,5,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 31 (0,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 9 (0,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 48 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 58 (2,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 88 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 32 (2,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 10 (2,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 6 (by decide) (by decide) (by decide) true (sign_at_index hs 59 (3,4,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 71 (3,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 81 (3,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 33 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 56 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 72 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 23 (4,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 11 (4,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 7 (4,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 73 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 6 (5,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 34 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 6 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 16 (6,7,8) false (by decide +kernel))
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

theorem geometryN0309 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0309) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  apply N0309_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0309, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.three_triangle_cost (t := .affine) p.clearance
        0 8 1 6 7 9 (by decide) ⟨(sign_at_index hs 6 (0,8,6) true (by decide +kernel)), (sign_at_index hs 86 (8,1,6) true (by decide +kernel)), (sign_at_index hs 59 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 5 (0,8,7) true (by decide +kernel)), (sign_at_index hs 90 (8,1,7) true (by decide +kernel)), (sign_at_index hs 65 (1,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 1 (0,8,9) true (by decide +kernel)), (sign_at_index hs 16 (8,1,9) true (by decide +kernel)), (sign_at_index hs 77 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0317 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0317) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', hprod⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0317_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0317, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 9 1 6 7 (by decide) ⟨(sign_at_index hs 11 (2,9,6) true (by decide +kernel)), (sign_at_index hs 87 (9,1,6) true (by decide +kernel)), (sign_at_index hs 83 (1,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 6 (2,9,7) true (by decide +kernel)), (sign_at_index hs 91 (9,1,7) true (by decide +kernel)), (sign_at_index hs 84 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 7 6 9 (by decide) ⟨(sign_at_index hs 55 (3,4,6) true (by decide +kernel)), (sign_at_index hs 31 (4,7,6) true (by decide +kernel)), (sign_at_index hs 29 (7,3,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 73 (3,4,9) true (by decide +kernel)), (sign_at_index hs 5 (4,7,9) true (by decide +kernel)), (sign_at_index hs 92 (7,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 1 7 6 (by decide) ⟨(sign_at_index hs 77 (3,1,6) true (by decide +kernel)), (sign_at_index hs 30 (1,7,6) true (by decide +kernel)), (sign_at_index hs 29 (7,3,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 8 7 6 9 (by decide) ⟨(sign_at_index hs 86 (3,8,6) true (by decide +kernel)), (sign_at_index hs 14 (8,7,6) true (by decide +kernel)), (sign_at_index hs 29 (7,3,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 16 (3,8,9) true (by decide +kernel)), (sign_at_index hs 3 (8,7,9) true (by decide +kernel)), (sign_at_index hs 92 (7,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 7 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 3) (V 7) (V 8)] at hf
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
      have hf := hprod
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 6 1 7 (by decide) ⟨(sign_at_index hs 59 (0,2,7) true (by decide +kernel)), (sign_at_index hs 28 (2,6,7) true (by decide +kernel)), (sign_at_index hs 30 (6,1,7) true (by decide +kernel)), (sign_at_index hs 64 (1,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 6 (by decide) (by decide) (by decide), eval_det_at .central 0 6 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 1 (by decide) (by decide) (by decide) true (sign_at_index hs 36 (0,2,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 59 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 60 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 84 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 67 (3,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 73 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 77 (3,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 80 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 29 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 88 (3,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 16 (3,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 52 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 7 (by decide) (by decide) (by decide) true (sign_at_index hs 62 (4,5,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 68 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 17 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 63 (5,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 69 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 1 (5,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 18 (5,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 30 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 6 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 13 (6,7,9) true (by decide +kernel))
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

theorem geometryN0322 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0322) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0322_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0322, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 5 7 6 (by decide) ⟨(sign_at_index hs 35 (3,5,6) true (by decide +kernel)), (sign_at_index hs 43 (5,7,6) true (by decide +kernel)), (sign_at_index hs 40 (7,3,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 5 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        4 5 6 8 9 (by decide) ⟨(sign_at_index hs 79 (4,5,8) true (by decide +kernel)), (sign_at_index hs 17 (5,6,8) true (by decide +kernel)), (sign_at_index hs 16 (6,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 85 (4,5,9) true (by decide +kernel)), (sign_at_index hs 6 (5,6,9) true (by decide +kernel)), (sign_at_index hs 5 (6,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        4 5 7 8 9 (by decide) ⟨(sign_at_index hs 79 (4,5,8) true (by decide +kernel)), (sign_at_index hs 13 (5,7,8) true (by decide +kernel)), (sign_at_index hs 19 (7,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 85 (4,5,9) true (by decide +kernel)), (sign_at_index hs 0 (5,7,9) true (by decide +kernel)), (sign_at_index hs 18 (7,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 5 7 (by decide) (by decide) (by decide)]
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
      have hf := p.spread_second 3 8 1 7 6 9 (by decide)
        ⟨(sign_at_index hs 90 (3,8,1) true (by decide +kernel)), (sign_at_index hs 100 (8,1,7) true (by decide +kernel)), (sign_at_index hs 89 (1,7,3) true (by decide +kernel)), (sign_at_index hs 101 (7,3,8) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 97 (3,8,6) true (by decide +kernel)), (sign_at_index hs 96 (8,1,6) true (by decide +kernel)), (sign_at_index hs 41 (1,7,6) true (by decide +kernel)), (sign_at_index hs 40 (7,3,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 27 (3,8,9) true (by decide +kernel)), (sign_at_index hs 26 (8,1,9) true (by decide +kernel)), (sign_at_index hs 102 (1,7,9) true (by decide +kernel)), (sign_at_index hs 103 (7,3,9) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 25 (8,7,6) true (by decide +kernel)) (sign_at_index hs 20 (8,7,9) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 88 (3,1,6) true (by decide +kernel)) (sign_at_index hs 91 (3,1,9) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 8) (V 6) (V 9) - sarea (V 7) (V 6) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .central 3 8 1 (by decide) (by decide) (by decide), eval_det_at .central 3 1 7 (by decide) (by decide) (by decide), eval_det_at .central 8 6 9 (by decide) (by decide) (by decide), eval_det_at .central 7 6 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 44 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 1 (by decide) (by decide) (by decide) true (sign_at_index hs 47 (0,2,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 70 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 92 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 93 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 38 (0,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 5 6 (by decide) (by decide) (by decide) false (sign_at_index hs 10 (2,5,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 95 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 88 (3,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 40 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 42 (4,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 19 (4,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 18 (4,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 28 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 74 (5,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 80 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 7 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 20 (7,8,9) true (by decide +kernel))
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
