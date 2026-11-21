module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData07
public import Heilbronn.Ten.SixBoundary.ExactHull.Tables29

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

theorem geometryN0422 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0422) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  apply N0422_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0422, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.three_triangle_cost (t := .affine) p.clearance
        3 4 6 7 8 9 (by decide) ⟨(sign_at_index hs 66 (3,4,7) true (by decide +kernel)), (sign_at_index hs 36 (4,6,7) true (by decide +kernel)), (sign_at_index hs 34 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 72 (3,4,8) true (by decide +kernel)), (sign_at_index hs 7 (4,6,8) true (by decide +kernel)), (sign_at_index hs 91 (6,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 78 (3,4,9) true (by decide +kernel)), (sign_at_index hs 2 (4,6,9) true (by decide +kernel)), (sign_at_index hs 93 (6,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 4 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 7 (by decide)
  exact List.forall_mem_nil _

theorem geometryN0424 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0424) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0424_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0424, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 4 1 6 9 (by decide) ⟨(sign_at_index hs 12 (0,4,6) true (by decide +kernel)), (sign_at_index hs 38 (4,1,6) true (by decide +kernel)), (sign_at_index hs 78 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 11 (0,4,9) true (by decide +kernel)), (sign_at_index hs 29 (4,1,9) true (by decide +kernel)), (sign_at_index hs 96 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 9 1 6 (by decide) ⟨(sign_at_index hs 15 (0,9,6) true (by decide +kernel)), (sign_at_index hs 107 (9,1,6) true (by decide +kernel)), (sign_at_index hs 78 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 6 7 8 (by decide) ⟨(sign_at_index hs 81 (3,4,7) true (by decide +kernel)), (sign_at_index hs 51 (4,6,7) true (by decide +kernel)), (sign_at_index hs 49 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 87 (3,4,8) true (by decide +kernel)), (sign_at_index hs 22 (4,6,8) true (by decide +kernel)), (sign_at_index hs 106 (6,3,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 1 6 7 (by decide) ⟨(sign_at_index hs 98 (3,1,7) true (by decide +kernel)), (sign_at_index hs 50 (1,6,7) true (by decide +kernel)), (sign_at_index hs 49 (6,3,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 9 6 7 (by decide) ⟨(sign_at_index hs 112 (3,9,7) true (by decide +kernel)), (sign_at_index hs 27 (9,6,7) true (by decide +kernel)), (sign_at_index hs 49 (6,3,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 6 9 (by decide) (by decide) (by decide)]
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
        0 9 5 1 6 (by decide) ⟨(sign_at_index hs 15 (0,9,6) true (by decide +kernel)), (sign_at_index hs 18 (9,5,6) true (by decide +kernel)), (sign_at_index hs 77 (5,1,6) true (by decide +kernel)), (sign_at_index hs 78 (1,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 9 5 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 3 4 9 7 8 (by decide) ⟨(sign_at_index hs 63 (2,3,4) true (by decide +kernel)), (sign_at_index hs 93 (3,4,9) true (by decide +kernel)), (sign_at_index hs 14 (4,9,2) true (by decide +kernel)), (sign_at_index hs 92 (9,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 80 (2,3,7) true (by decide +kernel)), (sign_at_index hs 81 (3,4,7) true (by decide +kernel)), (sign_at_index hs 9 (4,9,7) true (by decide +kernel)), (sign_at_index hs 8 (9,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 86 (2,3,8) true (by decide +kernel)), (sign_at_index hs 87 (3,4,8) true (by decide +kernel)), (sign_at_index hs 33 (4,9,8) true (by decide +kernel)), (sign_at_index hs 25 (9,2,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 2 3 4 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 4 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        3 4 5 7 8 9 (by decide) ⟨(sign_at_index hs 69 (3,4,5) true (by decide +kernel)), (sign_at_index hs 82 (4,5,7) true (by decide +kernel)), (sign_at_index hs 41 (5,7,3) true (by decide +kernel)), (sign_at_index hs 81 (7,3,4) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 87 (3,4,8) true (by decide +kernel)), (sign_at_index hs 88 (4,5,8) true (by decide +kernel)), (sign_at_index hs 6 (5,7,8) true (by decide +kernel)), (sign_at_index hs 110 (7,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 93 (3,4,9) true (by decide +kernel)), (sign_at_index hs 94 (4,5,9) true (by decide +kernel)), (sign_at_index hs 10 (5,7,9) true (by decide +kernel)), (sign_at_index hs 112 (7,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 4 5 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 5 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 9 7 8 (by decide) ⟨(sign_at_index hs 87 (3,4,8) true (by decide +kernel)), (sign_at_index hs 33 (4,9,8) true (by decide +kernel)), (sign_at_index hs 24 (9,7,8) true (by decide +kernel)), (sign_at_index hs 110 (7,3,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 4 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 9 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 53 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 73 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 11 (0,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 78 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 47 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 15 (0,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 7 (0,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 64 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 5 7 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (2,5,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 5 9 (by decide) (by decide) (by decide) false (sign_at_index hs 2 (2,5,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 103 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 8 (2,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 87 (3,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 98 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 100 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 49 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 112 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 72 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 30 (4,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 1 9 (by decide) (by decide) (by decide) true (sign_at_index hs 29 (4,1,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 51 (4,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 22 (4,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 17 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 9 (4,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 33 (4,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 10 (5,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 111 (1,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 31 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 6 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 26 (6,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 7 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 24 (7,8,9) true (by decide +kernel))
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

theorem geometryN0426 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0426) : False := by
  have p := q.lower
  have hbox := q.mixed_box hP hQ
  apply N0426_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0426, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 3 4 7 8 (by decide) ⟨(sign_at_index hs 86 (2,3,7) true (by decide +kernel)), (sign_at_index hs 87 (3,4,7) true (by decide +kernel)), (sign_at_index hs 5 (4,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 92 (2,3,8) true (by decide +kernel)), (sign_at_index hs 93 (3,4,8) true (by decide +kernel)), (sign_at_index hs 1 (4,2,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 3 4 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0427 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0427) : False := by
  have p := q.lower
  have hbox := q.mixed_box hP hQ
  have hfloor := mixed_support_area p.anchors p.clearance (by decide)
    p.lowerP p.lowerQ hP hQ
  have hsums := q.diagonal_sums .mixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0427_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0427, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 4 1 6 9 (by decide) ⟨(sign_at_index hs 14 (0,4,6) true (by decide +kernel)), (sign_at_index hs 40 (4,1,6) true (by decide +kernel)), (sign_at_index hs 80 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 13 (0,4,9) true (by decide +kernel)), (sign_at_index hs 31 (4,1,9) true (by decide +kernel)), (sign_at_index hs 98 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 8 1 6 9 (by decide) ⟨(sign_at_index hs 22 (0,8,6) true (by decide +kernel)), (sign_at_index hs 107 (8,1,6) true (by decide +kernel)), (sign_at_index hs 80 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 21 (0,8,9) true (by decide +kernel)), (sign_at_index hs 33 (8,1,9) true (by decide +kernel)), (sign_at_index hs 98 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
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
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 5 6 7 9 (by decide) ⟨(sign_at_index hs 43 (3,5,7) true (by decide +kernel)), (sign_at_index hs 54 (5,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 8 (3,5,9) true (by decide +kernel)), (sign_at_index hs 20 (5,6,9) true (by decide +kernel)), (sign_at_index hs 110 (6,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 8 6 7 (by decide) ⟨(sign_at_index hs 112 (3,8,7) true (by decide +kernel)), (sign_at_index hs 30 (8,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 3) (V 6) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 1 6 9 (by decide) ⟨(sign_at_index hs 31 (4,1,9) true (by decide +kernel)), (sign_at_index hs 109 (1,6,9) true (by decide +kernel)), (sign_at_index hs 19 (6,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 4 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        4 1 7 8 9 (by decide) ⟨(sign_at_index hs 32 (4,1,8) true (by decide +kernel)), (sign_at_index hs 111 (1,7,8) true (by decide +kernel)), (sign_at_index hs 6 (7,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 31 (4,1,9) true (by decide +kernel)), (sign_at_index hs 113 (1,7,9) true (by decide +kernel)), (sign_at_index hs 11 (7,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 4 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 9 7 8 (by decide) ⟨(sign_at_index hs 35 (4,9,8) true (by decide +kernel)), (sign_at_index hs 26 (9,7,8) true (by decide +kernel)), (sign_at_index hs 6 (7,4,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 4 7 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 4) (V 7) (V 9)] at hf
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
        2 3 4 9 7 8 (by decide) ⟨(sign_at_index hs 65 (2,3,4) true (by decide +kernel)), (sign_at_index hs 95 (3,4,9) true (by decide +kernel)), (sign_at_index hs 16 (4,9,2) true (by decide +kernel)), (sign_at_index hs 94 (9,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 82 (2,3,7) true (by decide +kernel)), (sign_at_index hs 83 (3,4,7) true (by decide +kernel)), (sign_at_index hs 11 (4,9,7) true (by decide +kernel)), (sign_at_index hs 10 (9,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 88 (2,3,8) true (by decide +kernel)), (sign_at_index hs 89 (3,4,8) true (by decide +kernel)), (sign_at_index hs 35 (4,9,8) true (by decide +kernel)), (sign_at_index hs 27 (9,2,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 2 3 4 (by decide) (by decide) (by decide), eval_det_at .mixed 2 4 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 7 8 (by decide) ⟨(sign_at_index hs 89 (3,4,8) true (by decide +kernel)), (sign_at_index hs 90 (4,5,8) true (by decide +kernel)), (sign_at_index hs 7 (5,7,8) true (by decide +kernel)), (sign_at_index hs 112 (7,3,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 3 4 5 (by decide) (by decide) (by decide), eval_det_at .mixed 3 5 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        3 4 9 6 7 8 (by decide) ⟨(sign_at_index hs 95 (3,4,9) true (by decide +kernel)), (sign_at_index hs 19 (4,9,6) true (by decide +kernel)), (sign_at_index hs 110 (9,6,3) true (by decide +kernel)), (sign_at_index hs 77 (6,3,4) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 83 (3,4,7) true (by decide +kernel)), (sign_at_index hs 11 (4,9,7) true (by decide +kernel)), (sign_at_index hs 29 (9,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 89 (3,4,8) true (by decide +kernel)), (sign_at_index hs 35 (4,9,8) true (by decide +kernel)), (sign_at_index hs 28 (9,6,8) true (by decide +kernel)), (sign_at_index hs 108 (6,3,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 3 4 9 (by decide) (by decide) (by decide), eval_det_at .mixed 3 9 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 9 7 8 (by decide) ⟨(sign_at_index hs 89 (3,4,8) true (by decide +kernel)), (sign_at_index hs 35 (4,9,8) true (by decide +kernel)), (sign_at_index hs 26 (9,7,8) true (by decide +kernel)), (sign_at_index hs 112 (7,3,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 3 4 9 (by decide) (by decide) (by decide), eval_det_at .mixed 3 9 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 8 9 6 7 (by decide) ⟨(sign_at_index hs 112 (3,8,7) true (by decide +kernel)), (sign_at_index hs 26 (8,9,7) true (by decide +kernel)), (sign_at_index hs 29 (9,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 3 8 9 (by decide) (by decide) (by decide), eval_det_at .mixed 3 9 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 9 1 6 7 (by decide) ⟨(sign_at_index hs 114 (3,9,7) true (by decide +kernel)), (sign_at_index hs 113 (9,1,7) true (by decide +kernel)), (sign_at_index hs 52 (1,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 3 9 1 (by decide) (by decide) (by decide), eval_det_at .mixed 3 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        4 5 6 7 8 9 (by decide) ⟨(sign_at_index hs 78 (4,5,6) true (by decide +kernel)), (sign_at_index hs 54 (5,6,7) true (by decide +kernel)), (sign_at_index hs 53 (6,7,4) true (by decide +kernel)), (sign_at_index hs 84 (7,4,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 90 (4,5,8) true (by decide +kernel)), (sign_at_index hs 25 (5,6,8) true (by decide +kernel)), (sign_at_index hs 30 (6,7,8) true (by decide +kernel)), (sign_at_index hs 6 (7,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 96 (4,5,9) true (by decide +kernel)), (sign_at_index hs 20 (5,6,9) true (by decide +kernel)), (sign_at_index hs 29 (6,7,9) true (by decide +kernel)), (sign_at_index hs 11 (7,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 5 6 (by decide) (by decide) (by decide), eval_det_at .mixed 4 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 9 7 8 (by decide) ⟨(sign_at_index hs 90 (4,5,8) true (by decide +kernel)), (sign_at_index hs 36 (5,9,8) true (by decide +kernel)), (sign_at_index hs 26 (9,7,8) true (by decide +kernel)), (sign_at_index hs 6 (7,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 5 9 (by decide) (by decide) (by decide), eval_det_at .mixed 4 9 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 1 6 8 9 (by decide) ⟨(sign_at_index hs 31 (4,1,9) true (by decide +kernel)), (sign_at_index hs 109 (1,6,9) true (by decide +kernel)), (sign_at_index hs 28 (6,8,9) true (by decide +kernel)), (sign_at_index hs 35 (8,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 1 6 (by decide) (by decide) (by decide), eval_det_at .mixed 4 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 6 7 8 9 (by decide) ⟨(sign_at_index hs 20 (5,6,9) true (by decide +kernel)), (sign_at_index hs 29 (6,7,9) true (by decide +kernel)), (sign_at_index hs 26 (7,8,9) true (by decide +kernel)), (sign_at_index hs 36 (8,5,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 5 6 7 (by decide) (by decide) (by decide), eval_det_at .mixed 5 7 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_first 2 3 8 1 7 9 (by decide)
        ⟨(sign_at_index hs 88 (2,3,8) true (by decide +kernel)), (sign_at_index hs 101 (3,8,1) true (by decide +kernel)), (sign_at_index hs 42 (8,1,2) true (by decide +kernel)), (sign_at_index hs 67 (1,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 82 (2,3,7) true (by decide +kernel)), (sign_at_index hs 112 (3,8,7) true (by decide +kernel)), (sign_at_index hs 111 (8,1,7) true (by decide +kernel)), (sign_at_index hs 106 (1,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 94 (2,3,9) true (by decide +kernel)), (sign_at_index hs 34 (3,8,9) true (by decide +kernel)), (sign_at_index hs 33 (8,1,9) true (by decide +kernel)), (sign_at_index hs 41 (1,2,9) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 5 (8,2,7) true (by decide +kernel)) (sign_at_index hs 27 (8,2,9) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 100 (3,1,7) true (by decide +kernel)) (sign_at_index hs 102 (3,1,9) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 2) (V 7) (V 9) - sarea (V 8) (V 7) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true, Bool.false_eq_true, ite_false]
      rw [eval_det_at .mixed 2 3 8 (by decide) (by decide) (by decide), eval_det_at .mixed 2 8 1 (by decide) (by decide) (by decide), eval_det_at .mixed 2 7 9 (by decide) (by decide) (by decide), eval_det_at .mixed 8 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 3 4 1 6 7 9 (by decide)
        ⟨(sign_at_index hs 72 (3,4,1) true (by decide +kernel)), (sign_at_index hs 40 (4,1,6) true (by decide +kernel)), (sign_at_index hs 99 (1,6,3) true (by decide +kernel)), (sign_at_index hs 77 (6,3,4) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 83 (3,4,7) true (by decide +kernel)), (sign_at_index hs 39 (4,1,7) true (by decide +kernel)), (sign_at_index hs 52 (1,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 95 (3,4,9) true (by decide +kernel)), (sign_at_index hs 31 (4,1,9) true (by decide +kernel)), (sign_at_index hs 109 (1,6,9) true (by decide +kernel)), (sign_at_index hs 110 (6,3,9) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 53 (4,6,7) true (by decide +kernel)) (sign_at_index hs 19 (4,6,9) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 100 (3,1,7) true (by decide +kernel)) (sign_at_index hs 102 (3,1,9) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 4) (V 7) (V 9) - sarea (V 6) (V 7) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .mixed 3 4 1 (by decide) (by decide) (by decide), eval_det_at .mixed 3 1 6 (by decide) (by decide) (by decide), eval_det_at .mixed 4 7 9 (by decide) (by decide) (by decide), eval_det_at .mixed 6 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_first 3 8 1 6 7 9 (by decide)
        ⟨(sign_at_index hs 101 (3,8,1) true (by decide +kernel)), (sign_at_index hs 107 (8,1,6) true (by decide +kernel)), (sign_at_index hs 99 (1,6,3) true (by decide +kernel)), (sign_at_index hs 108 (6,3,8) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 112 (3,8,7) true (by decide +kernel)), (sign_at_index hs 111 (8,1,7) true (by decide +kernel)), (sign_at_index hs 52 (1,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 34 (3,8,9) true (by decide +kernel)), (sign_at_index hs 33 (8,1,9) true (by decide +kernel)), (sign_at_index hs 109 (1,6,9) true (by decide +kernel)), (sign_at_index hs 110 (6,3,9) true (by decide +kernel))⟩
        (mul_neg_of_neg_of_pos (sign_at_index hs 100 (1,3,7) false (by decide +kernel)) (sign_at_index hs 102 (1,3,9) true (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 30 (8,6,7) true (by decide +kernel)) (sign_at_index hs 28 (8,6,9) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 3) (V 7) (V 9) - sarea (V 1) (V 7) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true, Bool.false_eq_true, ite_false]
      rw [eval_det_at .mixed 3 8 1 (by decide) (by decide) (by decide), eval_det_at .mixed 3 1 6 (by decide) (by decide) (by decide), eval_det_at .mixed 3 7 9 (by decide) (by decide) (by decide), eval_det_at .mixed 1 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 3 8 1 6 7 9 (by decide)
        ⟨(sign_at_index hs 101 (3,8,1) true (by decide +kernel)), (sign_at_index hs 107 (8,1,6) true (by decide +kernel)), (sign_at_index hs 99 (1,6,3) true (by decide +kernel)), (sign_at_index hs 108 (6,3,8) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 112 (3,8,7) true (by decide +kernel)), (sign_at_index hs 111 (8,1,7) true (by decide +kernel)), (sign_at_index hs 52 (1,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 34 (3,8,9) true (by decide +kernel)), (sign_at_index hs 33 (8,1,9) true (by decide +kernel)), (sign_at_index hs 109 (1,6,9) true (by decide +kernel)), (sign_at_index hs 110 (6,3,9) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 30 (8,6,7) true (by decide +kernel)) (sign_at_index hs 28 (8,6,9) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 100 (3,1,7) true (by decide +kernel)) (sign_at_index hs 102 (3,1,9) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 8) (V 7) (V 9) - sarea (V 6) (V 7) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .mixed 3 8 1 (by decide) (by decide) (by decide), eval_det_at .mixed 3 1 6 (by decide) (by decide) (by decide), eval_det_at .mixed 8 7 9 (by decide) (by decide) (by decide), eval_det_at .mixed 6 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 4 5 6 7 8 9 (by decide)
        ⟨(sign_at_index hs 78 (4,5,6) true (by decide +kernel)), (sign_at_index hs 54 (5,6,7) true (by decide +kernel)), (sign_at_index hs 53 (6,7,4) true (by decide +kernel)), (sign_at_index hs 84 (7,4,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 90 (4,5,8) true (by decide +kernel)), (sign_at_index hs 25 (5,6,8) true (by decide +kernel)), (sign_at_index hs 30 (6,7,8) true (by decide +kernel)), (sign_at_index hs 6 (7,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 96 (4,5,9) true (by decide +kernel)), (sign_at_index hs 20 (5,6,9) true (by decide +kernel)), (sign_at_index hs 29 (6,7,9) true (by decide +kernel)), (sign_at_index hs 11 (7,4,9) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 7 (5,7,8) true (by decide +kernel)) (sign_at_index hs 12 (5,7,9) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 24 (4,6,8) true (by decide +kernel)) (sign_at_index hs 19 (4,6,9) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 5) (V 8) (V 9) - sarea (V 7) (V 8) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .mixed 4 5 6 (by decide) (by decide) (by decide), eval_det_at .mixed 4 6 7 (by decide) (by decide) (by decide), eval_det_at .mixed 5 8 9 (by decide) (by decide) (by decide), eval_det_at .mixed 7 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 55 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 5 (by decide) (by decide) (by decide) true (sign_at_index hs 57 (0,2,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 75 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 81 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 3 9 (by decide) (by decide) (by decide) true (sign_at_index hs 45 (0,3,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 63 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 4 6 (by decide) (by decide) (by decide) true (sign_at_index hs 14 (0,4,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 80 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 49 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 22 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 17 (0,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 66 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 82 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 5 8 (by decide) (by decide) (by decide) false (sign_at_index hs 0 (2,5,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 105 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 41 (2,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 18 (2,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 5 (2,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 27 (2,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 7 (by decide) (by decide) (by decide) true (sign_at_index hs 83 (3,4,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 89 (3,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 100 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 51 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 74 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 90 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 32 (4,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 24 (4,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 19 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 6 (4,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 35 (4,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 20 (5,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 12 (5,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 36 (5,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 33 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 6 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 28 (6,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 7 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 26 (7,8,9) true (by decide +kernel))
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

theorem geometryN0429 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0429) : False := by
  have p := q.lower
  have hbox := q.mixed_box hP hQ
  have hfloor := mixed_support_area p.anchors p.clearance (by decide)
    p.lowerP p.lowerQ hP hQ
  have hsums := q.diagonal_sums .mixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0429_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0429, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 2 8 7 (by decide) ⟨(sign_at_index hs 81 (0,2,7) true (by decide +kernel)), (sign_at_index hs 5 (2,8,7) true (by decide +kernel)), (sign_at_index hs 4 (8,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 2 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 4 1 6 9 (by decide) ⟨(sign_at_index hs 14 (0,4,6) true (by decide +kernel)), (sign_at_index hs 40 (4,1,6) true (by decide +kernel)), (sign_at_index hs 80 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 13 (0,4,9) true (by decide +kernel)), (sign_at_index hs 31 (4,1,9) true (by decide +kernel)), (sign_at_index hs 98 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 8 1 6 9 (by decide) ⟨(sign_at_index hs 22 (0,8,6) true (by decide +kernel)), (sign_at_index hs 107 (8,1,6) true (by decide +kernel)), (sign_at_index hs 80 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 21 (0,8,9) true (by decide +kernel)), (sign_at_index hs 33 (8,1,9) true (by decide +kernel)), (sign_at_index hs 98 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 9 1 6 (by decide) ⟨(sign_at_index hs 17 (0,9,6) true (by decide +kernel)), (sign_at_index hs 109 (9,1,6) true (by decide +kernel)), (sign_at_index hs 80 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 1 7 (by decide) ⟨(sign_at_index hs 82 (2,3,7) true (by decide +kernel)), (sign_at_index hs 100 (3,1,7) true (by decide +kernel)), (sign_at_index hs 106 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 3 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 8 9 7 (by decide) ⟨(sign_at_index hs 5 (2,8,7) true (by decide +kernel)), (sign_at_index hs 26 (8,9,7) true (by decide +kernel)), (sign_at_index hs 10 (9,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 8 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 6 7 8 (by decide) ⟨(sign_at_index hs 83 (3,4,7) true (by decide +kernel)), (sign_at_index hs 53 (4,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 89 (3,4,8) true (by decide +kernel)), (sign_at_index hs 24 (4,6,8) true (by decide +kernel)), (sign_at_index hs 108 (6,3,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 5 6 7 9 (by decide) ⟨(sign_at_index hs 43 (3,5,7) true (by decide +kernel)), (sign_at_index hs 54 (5,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 8 (3,5,9) true (by decide +kernel)), (sign_at_index hs 20 (5,6,9) true (by decide +kernel)), (sign_at_index hs 110 (6,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 9 6 7 (by decide) ⟨(sign_at_index hs 114 (3,9,7) true (by decide +kernel)), (sign_at_index hs 29 (9,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 3) (V 6) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 6 9 (by decide) ⟨(sign_at_index hs 96 (4,5,9) true (by decide +kernel)), (sign_at_index hs 20 (5,6,9) true (by decide +kernel)), (sign_at_index hs 19 (6,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 4 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 6 7 9 (by decide) ⟨(sign_at_index hs 20 (5,6,9) true (by decide +kernel)), (sign_at_index hs 29 (6,7,9) true (by decide +kernel)), (sign_at_index hs 12 (7,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 5 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        1 7 8 9 (by decide) ⟨(sign_at_index hs 113 (1,7,9) true (by decide +kernel)), (sign_at_index hs 26 (7,8,9) true (by decide +kernel)), (sign_at_index hs 33 (8,1,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 1 7 8 (by decide) (by decide) (by decide)]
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
        0 3 9 6 7 (by decide) ⟨(sign_at_index hs 104 (0,3,7) true (by decide +kernel)), (sign_at_index hs 114 (3,9,7) true (by decide +kernel)), (sign_at_index hs 29 (9,6,7) true (by decide +kernel)), (sign_at_index hs 49 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 0 3 9 (by decide) (by decide) (by decide), eval_det_at .mixed 0 9 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 7 4 1 6 9 (by decide) ⟨(sign_at_index hs 3 (0,7,4) true (by decide +kernel)), (sign_at_index hs 39 (7,4,1) true (by decide +kernel)), (sign_at_index hs 63 (4,1,0) true (by decide +kernel)), (sign_at_index hs 86 (1,0,7) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 49 (0,7,6) true (by decide +kernel)), (sign_at_index hs 53 (7,4,6) true (by decide +kernel)), (sign_at_index hs 40 (4,1,6) true (by decide +kernel)), (sign_at_index hs 80 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 9 (0,7,9) true (by decide +kernel)), (sign_at_index hs 11 (7,4,9) true (by decide +kernel)), (sign_at_index hs 31 (4,1,9) true (by decide +kernel)), (sign_at_index hs 98 (1,0,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 0 7 4 (by decide) (by decide) (by decide), eval_det_at .mixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 8 4 1 6 9 (by decide) ⟨(sign_at_index hs 1 (0,8,4) true (by decide +kernel)), (sign_at_index hs 32 (8,4,1) true (by decide +kernel)), (sign_at_index hs 63 (4,1,0) true (by decide +kernel)), (sign_at_index hs 92 (1,0,8) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 22 (0,8,6) true (by decide +kernel)), (sign_at_index hs 24 (8,4,6) true (by decide +kernel)), (sign_at_index hs 40 (4,1,6) true (by decide +kernel)), (sign_at_index hs 80 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 21 (0,8,9) true (by decide +kernel)), (sign_at_index hs 35 (8,4,9) true (by decide +kernel)), (sign_at_index hs 31 (4,1,9) true (by decide +kernel)), (sign_at_index hs 98 (1,0,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 0 8 4 (by decide) (by decide) (by decide), eval_det_at .mixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 3 4 6 7 8 (by decide) ⟨(sign_at_index hs 65 (2,3,4) true (by decide +kernel)), (sign_at_index hs 77 (3,4,6) true (by decide +kernel)), (sign_at_index hs 48 (4,6,2) true (by decide +kernel)), (sign_at_index hs 76 (6,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 82 (2,3,7) true (by decide +kernel)), (sign_at_index hs 83 (3,4,7) true (by decide +kernel)), (sign_at_index hs 53 (4,6,7) true (by decide +kernel)), (sign_at_index hs 50 (6,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 88 (2,3,8) true (by decide +kernel)), (sign_at_index hs 89 (3,4,8) true (by decide +kernel)), (sign_at_index hs 24 (4,6,8) true (by decide +kernel)), (sign_at_index hs 23 (6,2,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 2 3 4 (by decide) (by decide) (by decide), eval_det_at .mixed 2 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 3 4 9 7 8 (by decide) ⟨(sign_at_index hs 65 (2,3,4) true (by decide +kernel)), (sign_at_index hs 95 (3,4,9) true (by decide +kernel)), (sign_at_index hs 16 (4,9,2) true (by decide +kernel)), (sign_at_index hs 94 (9,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 82 (2,3,7) true (by decide +kernel)), (sign_at_index hs 83 (3,4,7) true (by decide +kernel)), (sign_at_index hs 11 (4,9,7) true (by decide +kernel)), (sign_at_index hs 10 (9,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 88 (2,3,8) true (by decide +kernel)), (sign_at_index hs 89 (3,4,8) true (by decide +kernel)), (sign_at_index hs 35 (4,9,8) true (by decide +kernel)), (sign_at_index hs 27 (9,2,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 2 3 4 (by decide) (by decide) (by decide), eval_det_at .mixed 2 4 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := three_quad_cost p 3 4 5 6 7 8 9 (by decide)
        ⟨(sign_at_index hs 71 (3,4,5) true (by decide +kernel)), (sign_at_index hs 78 (4,5,6) true (by decide +kernel)), (sign_at_index hs 44 (5,6,3) true (by decide +kernel)), (sign_at_index hs 77 (6,3,4) true (by decide +kernel))⟩ ⟨(sign_at_index hs 83 (3,4,7) true (by decide +kernel)), (sign_at_index hs 84 (4,5,7) true (by decide +kernel)), (sign_at_index hs 54 (5,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 89 (3,4,8) true (by decide +kernel)), (sign_at_index hs 90 (4,5,8) true (by decide +kernel)), (sign_at_index hs 25 (5,6,8) true (by decide +kernel)), (sign_at_index hs 108 (6,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 95 (3,4,9) true (by decide +kernel)), (sign_at_index hs 96 (4,5,9) true (by decide +kernel)), (sign_at_index hs 20 (5,6,9) true (by decide +kernel)), (sign_at_index hs 110 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 3 4 5 (by decide) (by decide) (by decide), eval_det_at .mixed 3 5 6 (by decide) (by decide) (by decide)]
      norm_num [s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 5 1 7 9 (by decide) ⟨(sign_at_index hs 8 (3,5,9) true (by decide +kernel)), (sign_at_index hs 97 (5,1,9) true (by decide +kernel)), (sign_at_index hs 113 (1,7,9) true (by decide +kernel)), (sign_at_index hs 114 (7,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 3 5 1 (by decide) (by decide) (by decide), eval_det_at .mixed 3 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 6 9 (by decide) ⟨(sign_at_index hs 96 (4,5,9) true (by decide +kernel)), (sign_at_index hs 97 (5,1,9) true (by decide +kernel)), (sign_at_index hs 109 (1,6,9) true (by decide +kernel)), (sign_at_index hs 19 (6,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 5 1 (by decide) (by decide) (by decide), eval_det_at .mixed 4 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 6 8 9 (by decide) ⟨(sign_at_index hs 96 (4,5,9) true (by decide +kernel)), (sign_at_index hs 20 (5,6,9) true (by decide +kernel)), (sign_at_index hs 28 (6,8,9) true (by decide +kernel)), (sign_at_index hs 35 (8,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 4 5 6 (by decide) (by decide) (by decide), eval_det_at .mixed 4 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 3 8 1 6 7 9 (by decide)
        ⟨(sign_at_index hs 101 (3,8,1) true (by decide +kernel)), (sign_at_index hs 107 (8,1,6) true (by decide +kernel)), (sign_at_index hs 99 (1,6,3) true (by decide +kernel)), (sign_at_index hs 108 (6,3,8) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 112 (3,8,7) true (by decide +kernel)), (sign_at_index hs 111 (8,1,7) true (by decide +kernel)), (sign_at_index hs 52 (1,6,7) true (by decide +kernel)), (sign_at_index hs 51 (6,3,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 34 (3,8,9) true (by decide +kernel)), (sign_at_index hs 33 (8,1,9) true (by decide +kernel)), (sign_at_index hs 109 (1,6,9) true (by decide +kernel)), (sign_at_index hs 110 (6,3,9) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 30 (8,6,7) true (by decide +kernel)) (sign_at_index hs 28 (8,6,9) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 100 (3,1,7) true (by decide +kernel)) (sign_at_index hs 102 (3,1,9) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 8) (V 7) (V 9) - sarea (V 6) (V 7) (V 9))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .mixed 3 8 1 (by decide) (by decide) (by decide), eval_det_at .mixed 3 1 6 (by decide) (by decide) (by decide), eval_det_at .mixed 8 7 9 (by decide) (by decide) (by decide), eval_det_at .mixed 6 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 55 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 75 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 13 (0,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 80 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 49 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 17 (0,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 4 (0,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 0 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 9 (0,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 66 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 76 (2,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 82 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 105 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 5 (2,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 2 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 10 (2,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 89 (3,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 100 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 102 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 51 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 114 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 74 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 32 (4,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 24 (4,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 19 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 6 (4,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 11 (4,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 4 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 35 (4,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 79 (5,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 20 (5,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 5 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 12 (5,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 109 (1,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 113 (1,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 33 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 6 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 28 (6,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .mixed 7 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 26 (7,8,9) true (by decide +kernel))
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

theorem geometryN0432 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0432) : False := by
  have p := q.lower
  have hbox := q.mixed_box hP hQ
  apply N0432_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0432, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.three_triangle_cost (t := .affine) p.clearance
        0 8 1 6 7 9 (by decide) ⟨(sign_at_index hs 18 (0,8,6) true (by decide +kernel)), (sign_at_index hs 103 (8,1,6) true (by decide +kernel)), (sign_at_index hs 76 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (0,8,7) true (by decide +kernel)), (sign_at_index hs 107 (8,1,7) true (by decide +kernel)), (sign_at_index hs 82 (1,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 17 (0,8,9) true (by decide +kernel)), (sign_at_index hs 29 (8,1,9) true (by decide +kernel)), (sign_at_index hs 94 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
      linarith only [hf]
  exact List.forall_mem_nil _

end

end Heilbronn.Ten.SixBoundary.ExactHull
