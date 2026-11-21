module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData08
public import Heilbronn.Ten.SixBoundary.ExactHull.Tables46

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

theorem geometryN0653 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0653) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0653_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0653, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 6 (by decide) ⟨(sign_at_index hs 17 (0,4,6) true (by decide +kernel)), (sign_at_index hs 39 (4,1,6) true (by decide +kernel)), (sign_at_index hs 79 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 7 (by decide) ⟨(sign_at_index hs 81 (2,3,7) true (by decide +kernel)), (sign_at_index hs 42 (3,5,7) true (by decide +kernel)), (sign_at_index hs 4 (5,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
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
        3 4 8 9 (by decide) ⟨(sign_at_index hs 94 (3,4,9) true (by decide +kernel)), (sign_at_index hs 32 (4,8,9) true (by decide +kernel)), (sign_at_index hs 31 (8,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 1 9 8 (by decide) ⟨(sign_at_index hs 90 (5,1,8) true (by decide +kernel)), (sign_at_index hs 30 (1,9,8) true (by decide +kernel)), (sign_at_index hs 33 (9,5,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 5 1 9 (by decide) (by decide) (by decide)]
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
        0 2 3 6 7 (by decide) ⟨(sign_at_index hs 80 (0,2,7) true (by decide +kernel)), (sign_at_index hs 81 (2,3,7) true (by decide +kernel)), (sign_at_index hs 50 (3,6,7) true (by decide +kernel)), (sign_at_index hs 48 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 3 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 4 5 1 6 8 (by decide) ⟨(sign_at_index hs 61 (0,4,5) true (by decide +kernel)), (sign_at_index hs 73 (4,5,1) true (by decide +kernel)), (sign_at_index hs 63 (5,1,0) true (by decide +kernel)), (sign_at_index hs 62 (1,0,4) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 17 (0,4,6) true (by decide +kernel)), (sign_at_index hs 77 (4,5,6) true (by decide +kernel)), (sign_at_index hs 78 (5,1,6) true (by decide +kernel)), (sign_at_index hs 79 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 16 (0,4,8) true (by decide +kernel)), (sign_at_index hs 89 (4,5,8) true (by decide +kernel)), (sign_at_index hs 90 (5,1,8) true (by decide +kernel)), (sign_at_index hs 91 (1,0,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 4 5 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 8 5 1 6 (by decide) ⟨(sign_at_index hs 22 (0,8,6) true (by decide +kernel)), (sign_at_index hs 25 (8,5,6) true (by decide +kernel)), (sign_at_index hs 78 (5,1,6) true (by decide +kernel)), (sign_at_index hs 79 (1,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 8 5 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := three_quad_cost p 2 3 4 5 7 8 9 (by decide)
        ⟨(sign_at_index hs 64 (2,3,4) true (by decide +kernel)), (sign_at_index hs 70 (3,4,5) true (by decide +kernel)), (sign_at_index hs 67 (4,5,2) true (by decide +kernel)), (sign_at_index hs 65 (5,2,3) true (by decide +kernel))⟩ ⟨(sign_at_index hs 81 (2,3,7) true (by decide +kernel)), (sign_at_index hs 82 (3,4,7) true (by decide +kernel)), (sign_at_index hs 83 (4,5,7) true (by decide +kernel)), (sign_at_index hs 4 (5,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 87 (2,3,8) true (by decide +kernel)), (sign_at_index hs 88 (3,4,8) true (by decide +kernel)), (sign_at_index hs 89 (4,5,8) true (by decide +kernel)), (sign_at_index hs 2 (5,2,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 93 (2,3,9) true (by decide +kernel)), (sign_at_index hs 94 (3,4,9) true (by decide +kernel)), (sign_at_index hs 95 (4,5,9) true (by decide +kernel)), (sign_at_index hs 0 (5,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 2 3 4 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 4 5 (by decide) (by decide) (by decide)]
      norm_num [s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 3 4 8 7 9 (by decide) ⟨(sign_at_index hs 64 (2,3,4) true (by decide +kernel)), (sign_at_index hs 88 (3,4,8) true (by decide +kernel)), (sign_at_index hs 20 (4,8,2) true (by decide +kernel)), (sign_at_index hs 87 (8,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 81 (2,3,7) true (by decide +kernel)), (sign_at_index hs 82 (3,4,7) true (by decide +kernel)), (sign_at_index hs 9 (4,8,7) true (by decide +kernel)), (sign_at_index hs 8 (8,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 93 (2,3,9) true (by decide +kernel)), (sign_at_index hs 94 (3,4,9) true (by decide +kernel)), (sign_at_index hs 32 (4,8,9) true (by decide +kernel)), (sign_at_index hs 28 (8,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 2 3 4 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        3 4 5 7 8 9 (by decide) ⟨(sign_at_index hs 70 (3,4,5) true (by decide +kernel)), (sign_at_index hs 83 (4,5,7) true (by decide +kernel)), (sign_at_index hs 42 (5,7,3) true (by decide +kernel)), (sign_at_index hs 82 (7,3,4) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 88 (3,4,8) true (by decide +kernel)), (sign_at_index hs 89 (4,5,8) true (by decide +kernel)), (sign_at_index hs 10 (5,7,8) true (by decide +kernel)), (sign_at_index hs 111 (7,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 94 (3,4,9) true (by decide +kernel)), (sign_at_index hs 95 (4,5,9) true (by decide +kernel)), (sign_at_index hs 6 (5,7,9) true (by decide +kernel)), (sign_at_index hs 113 (7,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 4 5 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 5 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 6 7 9 (by decide) ⟨(sign_at_index hs 94 (3,4,9) true (by decide +kernel)), (sign_at_index hs 14 (4,6,9) true (by decide +kernel)), (sign_at_index hs 34 (6,7,9) true (by decide +kernel)), (sign_at_index hs 113 (7,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 4 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 9 8 (by decide) ⟨(sign_at_index hs 89 (4,5,8) true (by decide +kernel)), (sign_at_index hs 90 (5,1,8) true (by decide +kernel)), (sign_at_index hs 30 (1,9,8) true (by decide +kernel)), (sign_at_index hs 32 (9,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 4 5 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 4 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 54 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 80 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 103 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 62 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 5 9 (by decide) (by decide) (by decide) false (sign_at_index hs 1 (0,5,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 79 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 48 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 22 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 65 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 81 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 5 7 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (2,5,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 5 8 (by decide) (by decide) (by decide) false (sign_at_index hs 2 (2,5,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 104 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 8 (2,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 28 (2,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 94 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 101 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 50 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 113 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 31 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 73 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 89 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 95 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 24 (4,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 14 (4,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 78 (5,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 90 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 25 (5,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 10 (5,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 33 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 30 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 6 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 34 (6,7,9) true (by decide +kernel))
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

theorem geometryN0655 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0655) : False := by
  have p := q.lower
  have hB : InTriangle (X 1) (b,0) (c,0) (X 0) := ⟨(sign_at_index hs 87 (2,3,7) true (by decide +kernel)), (sign_at_index hs 56 (3,6,7) true (by decide +kernel)), (sign_at_index hs 55 (6,2,7) true (by decide +kernel))⟩
  have hbox := q.narrow_box hP hQ hB
  apply N0655_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsN0655, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 3 4 7 9 (by decide) ⟨(sign_at_index hs 87 (2,3,7) true (by decide +kernel)), (sign_at_index hs 88 (3,4,7) true (by decide +kernel)), (sign_at_index hs 5 (4,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 99 (2,3,9) true (by decide +kernel)), (sign_at_index hs 100 (3,4,9) true (by decide +kernel)), (sign_at_index hs 1 (4,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 3 4 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0656 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0656) : False := by
  have p := q.lower
  have hB : InTriangle (X 1) (b,0) (c,0) (X 0) := ⟨(sign_at_index hs 83 (2,3,7) true (by decide +kernel)), (sign_at_index hs 52 (3,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,2,7) true (by decide +kernel))⟩
  have hbox := q.narrow_box hP hQ hB
  obtain ⟨hfloor,hratio,hratio',-⟩ := p.narrow_constraints hP hB
  have hsums := q.diagonal_sums .narrow (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0656_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsN0656, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 8 1 6 (by decide) ⟨(sign_at_index hs 24 (0,8,6) true (by decide +kernel)), (sign_at_index hs 108 (8,1,6) true (by decide +kernel)), (sign_at_index hs 81 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 7 (by decide) ⟨(sign_at_index hs 83 (2,3,7) true (by decide +kernel)), (sign_at_index hs 44 (3,5,7) true (by decide +kernel)), (sign_at_index hs 2 (5,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 9 7 (by decide) ⟨(sign_at_index hs 83 (2,3,7) true (by decide +kernel)), (sign_at_index hs 115 (3,9,7) true (by decide +kernel)), (sign_at_index hs 5 (9,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 1 9 8 (by decide) ⟨(sign_at_index hs 92 (5,1,8) true (by decide +kernel)), (sign_at_index hs 32 (1,9,8) true (by decide +kernel)), (sign_at_index hs 35 (9,5,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 5 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 6 9 8 (by decide) ⟨(sign_at_index hs 27 (5,6,8) true (by decide +kernel)), (sign_at_index hs 29 (6,9,8) true (by decide +kernel)), (sign_at_index hs 35 (9,5,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 5 6 9 (by decide) (by decide) (by decide)]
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
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 6 7 (by decide) ⟨(sign_at_index hs 82 (0,2,7) true (by decide +kernel)), (sign_at_index hs 83 (2,3,7) true (by decide +kernel)), (sign_at_index hs 52 (3,6,7) true (by decide +kernel)), (sign_at_index hs 50 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 0 2 3 (by decide) (by decide) (by decide), eval_det_at .narrow 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 9 7 (by decide) ⟨(sign_at_index hs 82 (0,2,7) true (by decide +kernel)), (sign_at_index hs 83 (2,3,7) true (by decide +kernel)), (sign_at_index hs 115 (3,9,7) true (by decide +kernel)), (sign_at_index hs 4 (9,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 0 2 3 (by decide) (by decide) (by decide), eval_det_at .narrow 0 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 3 4 5 7 9 (by decide) ⟨(sign_at_index hs 66 (2,3,4) true (by decide +kernel)), (sign_at_index hs 72 (3,4,5) true (by decide +kernel)), (sign_at_index hs 69 (4,5,2) true (by decide +kernel)), (sign_at_index hs 67 (5,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 83 (2,3,7) true (by decide +kernel)), (sign_at_index hs 84 (3,4,7) true (by decide +kernel)), (sign_at_index hs 85 (4,5,7) true (by decide +kernel)), (sign_at_index hs 2 (5,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 95 (2,3,9) true (by decide +kernel)), (sign_at_index hs 96 (3,4,9) true (by decide +kernel)), (sign_at_index hs 97 (4,5,9) true (by decide +kernel)), (sign_at_index hs 0 (5,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 2 3 4 (by decide) (by decide) (by decide), eval_det_at .narrow 2 4 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 7 5 6 8 (by decide) ⟨(sign_at_index hs 10 (2,7,8) true (by decide +kernel)), (sign_at_index hs 12 (7,5,8) true (by decide +kernel)), (sign_at_index hs 27 (5,6,8) true (by decide +kernel)), (sign_at_index hs 25 (6,2,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 2 7 5 (by decide) (by decide) (by decide), eval_det_at .narrow 2 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 9 5 6 8 (by decide) ⟨(sign_at_index hs 30 (2,9,8) true (by decide +kernel)), (sign_at_index hs 35 (9,5,8) true (by decide +kernel)), (sign_at_index hs 27 (5,6,8) true (by decide +kernel)), (sign_at_index hs 25 (6,2,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 2 9 5 (by decide) (by decide) (by decide), eval_det_at .narrow 2 5 6 (by decide) (by decide) (by decide)]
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
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 6 9 8 (by decide) ⟨(sign_at_index hs 91 (4,5,8) true (by decide +kernel)), (sign_at_index hs 27 (5,6,8) true (by decide +kernel)), (sign_at_index hs 29 (6,9,8) true (by decide +kernel)), (sign_at_index hs 34 (9,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 4 5 6 (by decide) (by decide) (by decide), eval_det_at .narrow 4 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 8 7 9 (by decide) ⟨(sign_at_index hs 97 (4,5,9) true (by decide +kernel)), (sign_at_index hs 35 (5,8,9) true (by decide +kernel)), (sign_at_index hs 28 (8,7,9) true (by decide +kernel)), (sign_at_index hs 6 (7,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 4 5 8 (by decide) (by decide) (by decide), eval_det_at .narrow 4 8 7 (by decide) (by decide) (by decide)]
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
  · exact triangleFactor_nonneg p .narrow 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 56 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 82 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 105 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 81 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 24 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 31 (0,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 83 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 5 7 (by decide) (by decide) (by decide) false (sign_at_index hs 2 (2,5,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 106 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 25 (2,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 10 (2,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 5 (2,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 4 7 (by decide) (by decide) (by decide) true (sign_at_index hs 84 (3,4,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 103 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 52 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 113 (3,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 33 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 16 (4,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 6 (4,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 27 (5,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 12 (5,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 7 (5,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 35 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 32 (1,8,9) false (by decide +kernel))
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

theorem geometryN0657 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0657) : False := by
  have p := q.lower
  have hB : InTriangle (X 1) (b,0) (c,0) (X 0) := ⟨(sign_at_index hs 80 (2,3,7) true (by decide +kernel)), (sign_at_index hs 49 (3,6,7) true (by decide +kernel)), (sign_at_index hs 48 (6,2,7) true (by decide +kernel))⟩
  have hbox := q.narrow_box hP hQ hB
  obtain ⟨hfloor,hratio,hratio',-⟩ := p.narrow_constraints hP hB
  have hsums := q.diagonal_sums .narrow (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0657_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsN0657, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        5 6 7 8 9 (by decide) ⟨(sign_at_index hs 24 (5,6,8) true (by decide +kernel)), (sign_at_index hs 34 (6,7,8) true (by decide +kernel)), (sign_at_index hs 9 (7,5,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 14 (5,6,9) true (by decide +kernel)), (sign_at_index hs 33 (6,7,9) true (by decide +kernel)), (sign_at_index hs 4 (7,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 5 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 17 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 18 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 9 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hmix.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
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
  · exact triangleFactor_nonneg p .narrow 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 80 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 103 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 49 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0658 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0658) : False := by
  have p := q.lower
  have hB : InTriangle (X 1) (b,0) (c,0) (X 0) := ⟨(sign_at_index hs 83 (2,3,7) true (by decide +kernel)), (sign_at_index hs 52 (3,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,2,7) true (by decide +kernel))⟩
  have hbox := q.narrow_box hP hQ hB
  obtain ⟨hfloor,hratio,hratio',-⟩ := p.narrow_constraints hP hB
  have hsums := q.diagonal_sums .narrow (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0658_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsN0658, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 2 9 7 (by decide) ⟨(sign_at_index hs 82 (0,2,7) true (by decide +kernel)), (sign_at_index hs 5 (2,9,7) true (by decide +kernel)), (sign_at_index hs 4 (9,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 2 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 8 1 6 (by decide) ⟨(sign_at_index hs 24 (0,8,6) true (by decide +kernel)), (sign_at_index hs 108 (8,1,6) true (by decide +kernel)), (sign_at_index hs 81 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
      linarith only [hf]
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
        2 3 8 7 (by decide) ⟨(sign_at_index hs 83 (2,3,7) true (by decide +kernel)), (sign_at_index hs 113 (3,8,7) true (by decide +kernel)), (sign_at_index hs 10 (8,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 3 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 7 9 (by decide) ⟨(sign_at_index hs 96 (3,4,9) true (by decide +kernel)), (sign_at_index hs 6 (4,7,9) true (by decide +kernel)), (sign_at_index hs 115 (7,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 3 4 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 6 8 (by decide) ⟨(sign_at_index hs 91 (4,5,8) true (by decide +kernel)), (sign_at_index hs 27 (5,6,8) true (by decide +kernel)), (sign_at_index hs 26 (6,4,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 4 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 1 9 8 (by decide) ⟨(sign_at_index hs 92 (5,1,8) true (by decide +kernel)), (sign_at_index hs 32 (1,9,8) true (by decide +kernel)), (sign_at_index hs 35 (9,5,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 5 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 1 (by decide)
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
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 6 7 (by decide) ⟨(sign_at_index hs 82 (0,2,7) true (by decide +kernel)), (sign_at_index hs 83 (2,3,7) true (by decide +kernel)), (sign_at_index hs 52 (3,6,7) true (by decide +kernel)), (sign_at_index hs 50 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 0 2 3 (by decide) (by decide) (by decide), eval_det_at .narrow 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 7 5 1 6 8 (by decide) ⟨(sign_at_index hs 2 (0,7,5) true (by decide +kernel)), (sign_at_index hs 86 (7,5,1) true (by decide +kernel)), (sign_at_index hs 65 (5,1,0) true (by decide +kernel)), (sign_at_index hs 87 (1,0,7) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 50 (0,7,6) true (by decide +kernel)), (sign_at_index hs 55 (7,5,6) true (by decide +kernel)), (sign_at_index hs 80 (5,1,6) true (by decide +kernel)), (sign_at_index hs 81 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 9 (0,7,8) true (by decide +kernel)), (sign_at_index hs 12 (7,5,8) true (by decide +kernel)), (sign_at_index hs 92 (5,1,8) true (by decide +kernel)), (sign_at_index hs 93 (1,0,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 0 7 5 (by decide) (by decide) (by decide), eval_det_at .narrow 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 3 4 8 7 9 (by decide) ⟨(sign_at_index hs 66 (2,3,4) true (by decide +kernel)), (sign_at_index hs 90 (3,4,8) true (by decide +kernel)), (sign_at_index hs 22 (4,8,2) true (by decide +kernel)), (sign_at_index hs 89 (8,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 83 (2,3,7) true (by decide +kernel)), (sign_at_index hs 84 (3,4,7) true (by decide +kernel)), (sign_at_index hs 11 (4,8,7) true (by decide +kernel)), (sign_at_index hs 10 (8,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 95 (2,3,9) true (by decide +kernel)), (sign_at_index hs 96 (3,4,9) true (by decide +kernel)), (sign_at_index hs 34 (4,8,9) true (by decide +kernel)), (sign_at_index hs 30 (8,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 2 3 4 (by decide) (by decide) (by decide), eval_det_at .narrow 2 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 9 8 7 (by decide) ⟨(sign_at_index hs 83 (2,3,7) true (by decide +kernel)), (sign_at_index hs 115 (3,9,7) true (by decide +kernel)), (sign_at_index hs 28 (9,8,7) true (by decide +kernel)), (sign_at_index hs 10 (8,2,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 2 3 9 (by decide) (by decide) (by decide), eval_det_at .narrow 2 9 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 8 9 (by decide) ⟨(sign_at_index hs 96 (3,4,9) true (by decide +kernel)), (sign_at_index hs 97 (4,5,9) true (by decide +kernel)), (sign_at_index hs 35 (5,8,9) true (by decide +kernel)), (sign_at_index hs 33 (8,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 3 4 5 (by decide) (by decide) (by decide), eval_det_at .narrow 3 5 8 (by decide) (by decide) (by decide)]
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
  · exact triangleFactor_nonneg p .narrow 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 56 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 82 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 105 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 81 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 50 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 24 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 4 (0,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 67 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 106 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 107 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 51 (2,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 10 (2,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 5 (2,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 96 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 52 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 115 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 75 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 91 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 54 (4,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 26 (4,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 16 (4,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 6 (4,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 34 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 92 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 27 (5,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 12 (5,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 35 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 32 (1,8,9) false (by decide +kernel))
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

theorem geometryN0659 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0659) : False := by
  have p := q.lower
  have hB : InTriangle (X 1) (b,0) (c,0) (X 0) := ⟨(sign_at_index hs 83 (2,3,7) true (by decide +kernel)), (sign_at_index hs 52 (3,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,2,7) true (by decide +kernel))⟩
  have hbox := q.narrow_box hP hQ hB
  apply N0659_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsN0659, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 4 6 7 9 (by decide) ⟨(sign_at_index hs 2 (2,4,7) true (by decide +kernel)), (sign_at_index hs 54 (4,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (2,4,9) true (by decide +kernel)), (sign_at_index hs 16 (4,6,9) true (by decide +kernel)), (sign_at_index hs 15 (6,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 3 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 9 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := three_quad_cost p 2 4 5 6 7 8 9 (by decide)
        ⟨(sign_at_index hs 69 (2,4,5) true (by decide +kernel)), (sign_at_index hs 79 (4,5,6) true (by decide +kernel)), (sign_at_index hs 48 (5,6,2) true (by decide +kernel)), (sign_at_index hs 49 (6,2,4) true (by decide +kernel))⟩ ⟨(sign_at_index hs 2 (2,4,7) true (by decide +kernel)), (sign_at_index hs 85 (4,5,7) true (by decide +kernel)), (sign_at_index hs 55 (5,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 22 (2,4,8) true (by decide +kernel)), (sign_at_index hs 91 (4,5,8) true (by decide +kernel)), (sign_at_index hs 27 (5,6,8) true (by decide +kernel)), (sign_at_index hs 25 (6,2,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (2,4,9) true (by decide +kernel)), (sign_at_index hs 97 (4,5,9) true (by decide +kernel)), (sign_at_index hs 17 (5,6,9) true (by decide +kernel)), (sign_at_index hs 15 (6,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 2 4 5 (by decide) (by decide) (by decide), eval_det_at .narrow 2 5 6 (by decide) (by decide) (by decide)]
      norm_num [s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 106 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

end

end Heilbronn.Ten.SixBoundary.ExactHull
