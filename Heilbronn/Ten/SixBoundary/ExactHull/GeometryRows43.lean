module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData08
public import Heilbronn.Ten.SixBoundary.ExactHull.Tables43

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

theorem geometryN0612 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0612) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0612_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0612, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        5 1 7 8 9 (by decide) ⟨(sign_at_index hs 74 (5,1,8) true (by decide +kernel)), (sign_at_index hs 94 (1,7,8) true (by decide +kernel)), (sign_at_index hs 5 (7,5,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 80 (5,1,9) true (by decide +kernel)), (sign_at_index hs 96 (1,7,9) true (by decide +kernel)), (sign_at_index hs 6 (7,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 5 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        6 7 8 9 (by decide) ⟨(sign_at_index hs 18 (6,7,9) true (by decide +kernel)), (sign_at_index hs 10 (7,8,9) true (by decide +kernel)), (sign_at_index hs 11 (8,6,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 6 7 8 (by decide) (by decide) (by decide)]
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
        0 2 3 6 7 (by decide) ⟨(sign_at_index hs 64 (0,2,7) true (by decide +kernel)), (sign_at_index hs 65 (2,3,7) true (by decide +kernel)), (sign_at_index hs 34 (3,6,7) true (by decide +kernel)), (sign_at_index hs 32 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 3 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 7 1 6 (by decide) ⟨(sign_at_index hs 58 (0,2,6) true (by decide +kernel)), (sign_at_index hs 33 (2,7,6) true (by decide +kernel)), (sign_at_index hs 35 (7,1,6) true (by decide +kernel)), (sign_at_index hs 63 (1,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 7 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 7 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 7 8 1 6 9 (by decide) ⟨(sign_at_index hs 2 (0,7,8) true (by decide +kernel)), (sign_at_index hs 94 (7,8,1) true (by decide +kernel)), (sign_at_index hs 75 (8,1,0) true (by decide +kernel)), (sign_at_index hs 69 (1,0,7) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 32 (0,7,6) true (by decide +kernel)), (sign_at_index hs 19 (7,8,6) true (by decide +kernel)), (sign_at_index hs 90 (8,1,6) true (by decide +kernel)), (sign_at_index hs 63 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 1 (0,7,9) true (by decide +kernel)), (sign_at_index hs 10 (7,8,9) true (by decide +kernel)), (sign_at_index hs 14 (8,1,9) true (by decide +kernel)), (sign_at_index hs 81 (1,0,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 7 8 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 8 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 7 8 6 9 (by decide) ⟨(sign_at_index hs 0 (2,7,9) true (by decide +kernel)), (sign_at_index hs 10 (7,8,9) true (by decide +kernel)), (sign_at_index hs 11 (8,6,9) true (by decide +kernel)), (sign_at_index hs 20 (6,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 2 7 8 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 8 6 7 9 (by decide) ⟨(sign_at_index hs 15 (3,8,9) true (by decide +kernel)), (sign_at_index hs 11 (8,6,9) true (by decide +kernel)), (sign_at_index hs 18 (6,7,9) true (by decide +kernel)), (sign_at_index hs 97 (7,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 8 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 38 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 5 (by decide) (by decide) (by decide) true (sign_at_index hs 40 (0,2,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 64 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 8 (by decide) (by decide) (by decide) true (sign_at_index hs 70 (0,2,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 87 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 46 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 63 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 1 (0,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 49 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 65 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 4 6 (by decide) (by decide) (by decide) true (sign_at_index hs 31 (2,4,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 88 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 89 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 3 (2,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 0 (2,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 54 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 78 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 85 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 34 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 15 (3,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 73 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 16 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 74 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 5 (5,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 6 (5,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 17 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 35 (1,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 90 (1,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 14 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 6 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 11 (6,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 7 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 10 (7,8,9) true (by decide +kernel))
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

theorem geometryN0618 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0618) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0618_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0618, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 3 6 7 (by decide) ⟨(sign_at_index hs 87 (0,3,7) true (by decide +kernel)), (sign_at_index hs 34 (3,6,7) true (by decide +kernel)), (sign_at_index hs 32 (6,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 6 7 (by decide) ⟨(sign_at_index hs 65 (2,3,7) true (by decide +kernel)), (sign_at_index hs 34 (3,6,7) true (by decide +kernel)), (sign_at_index hs 33 (6,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 3 6 (by decide) (by decide) (by decide)]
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
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 6 7 (by decide) ⟨(sign_at_index hs 64 (0,2,7) true (by decide +kernel)), (sign_at_index hs 65 (2,3,7) true (by decide +kernel)), (sign_at_index hs 34 (3,6,7) true (by decide +kernel)), (sign_at_index hs 32 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 3 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := three_quad_cost p 0 2 3 8 6 7 9 (by decide)
        ⟨(sign_at_index hs 38 (0,2,3) true (by decide +kernel)), (sign_at_index hs 71 (2,3,8) true (by decide +kernel)), (sign_at_index hs 29 (3,8,0) true (by decide +kernel)), (sign_at_index hs 70 (8,0,2) true (by decide +kernel))⟩ ⟨(sign_at_index hs 58 (0,2,6) true (by decide +kernel)), (sign_at_index hs 59 (2,3,6) true (by decide +kernel)), (sign_at_index hs 91 (3,8,6) true (by decide +kernel)), (sign_at_index hs 6 (8,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 64 (0,2,7) true (by decide +kernel)), (sign_at_index hs 65 (2,3,7) true (by decide +kernel)), (sign_at_index hs 95 (3,8,7) true (by decide +kernel)), (sign_at_index hs 5 (8,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 76 (0,2,9) true (by decide +kernel)), (sign_at_index hs 77 (2,3,9) true (by decide +kernel)), (sign_at_index hs 15 (3,8,9) true (by decide +kernel)), (sign_at_index hs 0 (8,0,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 3 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 3 8 (by decide) (by decide) (by decide)]
      norm_num [s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 3 8 1 7 9 (by decide) ⟨(sign_at_index hs 71 (2,3,8) true (by decide +kernel)), (sign_at_index hs 84 (3,8,1) true (by decide +kernel)), (sign_at_index hs 25 (8,1,2) true (by decide +kernel)), (sign_at_index hs 50 (1,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 65 (2,3,7) true (by decide +kernel)), (sign_at_index hs 95 (3,8,7) true (by decide +kernel)), (sign_at_index hs 94 (8,1,7) true (by decide +kernel)), (sign_at_index hs 89 (1,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 77 (2,3,9) true (by decide +kernel)), (sign_at_index hs 15 (3,8,9) true (by decide +kernel)), (sign_at_index hs 14 (8,1,9) true (by decide +kernel)), (sign_at_index hs 24 (1,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 2 3 8 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 8 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 46 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 6 (0,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 88 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 74 (5,1,8) true (by decide +kernel))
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
      have hf := p.anchors.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0619 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0619) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0619_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0619, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 6 7 (by decide) ⟨(sign_at_index hs 64 (2,3,7) true (by decide +kernel)), (sign_at_index hs 33 (3,6,7) true (by decide +kernel)), (sign_at_index hs 32 (6,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 1 8 9 (by decide) ⟨(sign_at_index hs 71 (3,4,8) true (by decide +kernel)), (sign_at_index hs 4 (4,1,8) true (by decide +kernel)), (sign_at_index hs 83 (1,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 77 (3,4,9) true (by decide +kernel)), (sign_at_index hs 3 (4,1,9) true (by decide +kernel)), (sign_at_index hs 84 (1,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 5 1 8 9 (by decide) ⟨(sign_at_index hs 12 (3,5,8) true (by decide +kernel)), (sign_at_index hs 73 (5,1,8) true (by decide +kernel)), (sign_at_index hs 83 (1,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 11 (3,5,9) true (by decide +kernel)), (sign_at_index hs 79 (5,1,9) true (by decide +kernel)), (sign_at_index hs 84 (1,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 8 1 9 (by decide) ⟨(sign_at_index hs 14 (3,8,9) true (by decide +kernel)), (sign_at_index hs 13 (8,1,9) true (by decide +kernel)), (sign_at_index hs 84 (1,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 3) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 6 9 8 (by decide) ⟨(sign_at_index hs 7 (4,6,8) true (by decide +kernel)), (sign_at_index hs 10 (6,9,8) true (by decide +kernel)), (sign_at_index hs 15 (9,4,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 4 6 9 (by decide) (by decide) (by decide)]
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
      have hf := hmix.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 6 7 (by decide) ⟨(sign_at_index hs 63 (0,2,7) true (by decide +kernel)), (sign_at_index hs 64 (2,3,7) true (by decide +kernel)), (sign_at_index hs 33 (3,6,7) true (by decide +kernel)), (sign_at_index hs 31 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 3 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := three_quad_cost p 2 3 4 6 7 8 9 (by decide)
        ⟨(sign_at_index hs 47 (2,3,4) true (by decide +kernel)), (sign_at_index hs 59 (3,4,6) true (by decide +kernel)), (sign_at_index hs 30 (4,6,2) true (by decide +kernel)), (sign_at_index hs 58 (6,2,3) true (by decide +kernel))⟩ ⟨(sign_at_index hs 64 (2,3,7) true (by decide +kernel)), (sign_at_index hs 65 (3,4,7) true (by decide +kernel)), (sign_at_index hs 35 (4,6,7) true (by decide +kernel)), (sign_at_index hs 32 (6,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 70 (2,3,8) true (by decide +kernel)), (sign_at_index hs 71 (3,4,8) true (by decide +kernel)), (sign_at_index hs 7 (4,6,8) true (by decide +kernel)), (sign_at_index hs 6 (6,2,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 76 (2,3,9) true (by decide +kernel)), (sign_at_index hs 77 (3,4,9) true (by decide +kernel)), (sign_at_index hs 2 (4,6,9) true (by decide +kernel)), (sign_at_index hs 19 (6,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 2 3 4 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 4 6 (by decide) (by decide) (by decide)]
      norm_num [s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 3 8 6 7 9 (by decide) ⟨(sign_at_index hs 70 (2,3,8) true (by decide +kernel)), (sign_at_index hs 90 (3,8,6) true (by decide +kernel)), (sign_at_index hs 6 (8,6,2) true (by decide +kernel)), (sign_at_index hs 58 (6,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 64 (2,3,7) true (by decide +kernel)), (sign_at_index hs 94 (3,8,7) true (by decide +kernel)), (sign_at_index hs 18 (8,6,7) true (by decide +kernel)), (sign_at_index hs 32 (6,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 76 (2,3,9) true (by decide +kernel)), (sign_at_index hs 14 (3,8,9) true (by decide +kernel)), (sign_at_index hs 10 (8,6,9) true (by decide +kernel)), (sign_at_index hs 19 (6,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 2 3 8 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 9 6 7 (by decide) ⟨(sign_at_index hs 64 (2,3,7) true (by decide +kernel)), (sign_at_index hs 96 (3,9,7) true (by decide +kernel)), (sign_at_index hs 17 (9,6,7) true (by decide +kernel)), (sign_at_index hs 32 (6,2,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 2 3 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 9 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 1 6 9 8 (by decide) ⟨(sign_at_index hs 73 (5,1,8) true (by decide +kernel)), (sign_at_index hs 89 (1,6,8) true (by decide +kernel)), (sign_at_index hs 10 (6,9,8) true (by decide +kernel)), (sign_at_index hs 16 (9,5,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 5 1 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 5 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 37 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 62 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 48 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 87 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 12 (3,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 84 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 14 (3,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 56 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 72 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 78 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 7 (4,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 15 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 16 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 13 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 6 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 10 (6,8,9) false (by decide +kernel))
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
      have hf := hsums.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0623 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0623) : False := by
  have p := q.lower
  have hB : InTriangle (X 1) (b,0) (c,0) (X 0) := ⟨(sign_at_index hs 76 (2,3,7) true (by decide +kernel)), (sign_at_index hs 45 (3,6,7) true (by decide +kernel)), (sign_at_index hs 44 (6,2,7) true (by decide +kernel))⟩
  have hbox := q.narrow_box hP hQ hB
  apply N0623_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsN0623, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 3 8 7 9 (by decide) ⟨(sign_at_index hs 76 (2,3,7) true (by decide +kernel)), (sign_at_index hs 106 (3,8,7) true (by decide +kernel)), (sign_at_index hs 3 (8,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 88 (2,3,9) true (by decide +kernel)), (sign_at_index hs 26 (3,8,9) true (by decide +kernel)), (sign_at_index hs 0 (8,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 3 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0625 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0625) : False := by
  have p := q.lower
  have hB : InTriangle (X 1) (b,0) (c,0) (X 0) := ⟨(sign_at_index hs 79 (2,3,7) true (by decide +kernel)), (sign_at_index hs 48 (3,6,7) true (by decide +kernel)), (sign_at_index hs 47 (6,2,7) true (by decide +kernel))⟩
  have hbox := q.narrow_box hP hQ hB
  obtain ⟨-,hratio,hratio',-⟩ := p.narrow_constraints hP hB
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0625_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsN0625, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 6 7 (by decide) ⟨(sign_at_index hs 79 (2,3,7) true (by decide +kernel)), (sign_at_index hs 48 (3,6,7) true (by decide +kernel)), (sign_at_index hs 47 (6,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 5 6 7 8 (by decide) ⟨(sign_at_index hs 3 (2,5,7) true (by decide +kernel)), (sign_at_index hs 51 (5,6,7) true (by decide +kernel)), (sign_at_index hs 47 (6,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (2,5,8) true (by decide +kernel)), (sign_at_index hs 23 (5,6,8) true (by decide +kernel)), (sign_at_index hs 21 (6,2,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 6 8 (by decide) ⟨(sign_at_index hs 87 (4,5,8) true (by decide +kernel)), (sign_at_index hs 23 (5,6,8) true (by decide +kernel)), (sign_at_index hs 22 (6,4,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 4 5 6 (by decide) (by decide) (by decide)]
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
  · exact boxFactor_nonneg hbox 9 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hmix.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 3 4 6 7 9 (by decide) ⟨(sign_at_index hs 62 (2,3,4) true (by decide +kernel)), (sign_at_index hs 74 (3,4,6) true (by decide +kernel)), (sign_at_index hs 45 (4,6,2) true (by decide +kernel)), (sign_at_index hs 73 (6,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 79 (2,3,7) true (by decide +kernel)), (sign_at_index hs 80 (3,4,7) true (by decide +kernel)), (sign_at_index hs 50 (4,6,7) true (by decide +kernel)), (sign_at_index hs 47 (6,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 91 (2,3,9) true (by decide +kernel)), (sign_at_index hs 92 (3,4,9) true (by decide +kernel)), (sign_at_index hs 12 (4,6,9) true (by decide +kernel)), (sign_at_index hs 11 (6,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 2 3 4 (by decide) (by decide) (by decide), eval_det_at .narrow 2 4 6 (by decide) (by decide) (by decide)]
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
  · exact triangleFactor_nonneg p .narrow 2 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 66 (2,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 102 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 68 (3,4,5) true (by decide +kernel))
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
  exact List.forall_mem_nil _

theorem geometryN0626 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0626) : False := by
  have p := q.lower
  have hB : InTriangle (X 1) (b,0) (c,0) (X 0) := ⟨(sign_at_index hs 79 (2,3,7) true (by decide +kernel)), (sign_at_index hs 48 (3,6,7) true (by decide +kernel)), (sign_at_index hs 47 (6,2,7) true (by decide +kernel))⟩
  have hbox := q.narrow_box hP hQ hB
  obtain ⟨-,-,hratio',-⟩ := p.narrow_constraints hP hB
  apply N0626_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsN0626, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 7 1 6 (by decide) ⟨(sign_at_index hs 46 (0,7,6) true (by decide +kernel)), (sign_at_index hs 49 (7,1,6) true (by decide +kernel)), (sign_at_index hs 77 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 7)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 5 7 8 9 (by decide) ⟨(sign_at_index hs 27 (3,5,8) true (by decide +kernel)), (sign_at_index hs 8 (5,7,8) true (by decide +kernel)), (sign_at_index hs 109 (7,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 26 (3,5,9) true (by decide +kernel)), (sign_at_index hs 2 (5,7,9) true (by decide +kernel)), (sign_at_index hs 111 (7,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 3 5 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 16 (by decide)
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
        0 2 7 1 6 (by decide) ⟨(sign_at_index hs 72 (0,2,6) true (by decide +kernel)), (sign_at_index hs 47 (2,7,6) true (by decide +kernel)), (sign_at_index hs 49 (7,1,6) true (by decide +kernel)), (sign_at_index hs 77 (1,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 0 2 7 (by decide) (by decide) (by decide), eval_det_at .narrow 0 7 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hratio'
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

end

end Heilbronn.Ten.SixBoundary.ExactHull
