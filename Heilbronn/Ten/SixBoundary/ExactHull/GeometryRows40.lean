module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData08
public import Heilbronn.Ten.SixBoundary.ExactHull.Tables40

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

theorem geometryN0570 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0570) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0570_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0570, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        4 6 7 8 9 (by decide) ⟨(sign_at_index hs 13 (4,6,8) true (by decide +kernel)), (sign_at_index hs 28 (6,7,8) true (by decide +kernel)), (sign_at_index hs 8 (7,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 17 (4,6,9) true (by decide +kernel)), (sign_at_index hs 27 (6,7,9) true (by decide +kernel)), (sign_at_index hs 5 (7,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 4 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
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
  · exact boxFactor_nonneg hbox 3 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hmix.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 74 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 97 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 43 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0571 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0571) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0571_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0571, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 6 7 (by decide) ⟨(sign_at_index hs 74 (2,3,7) true (by decide +kernel)), (sign_at_index hs 43 (3,6,7) true (by decide +kernel)), (sign_at_index hs 42 (6,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 8 6 7 9 (by decide) ⟨(sign_at_index hs 7 (2,8,7) true (by decide +kernel)), (sign_at_index hs 28 (8,6,7) true (by decide +kernel)), (sign_at_index hs 42 (6,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (2,8,9) true (by decide +kernel)), (sign_at_index hs 20 (8,6,9) true (by decide +kernel)), (sign_at_index hs 29 (6,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 6) (V 8)] at hf
      linarith only [hf]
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
  · exact boxFactor_nonneg hbox 19 (by decide)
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
  · exact boxFactor_nonneg hbox 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hmix.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 1 7 8 9 (by decide) ⟨(sign_at_index hs 21 (4,1,9) true (by decide +kernel)), (sign_at_index hs 105 (1,7,9) true (by decide +kernel)), (sign_at_index hs 15 (7,8,9) true (by decide +kernel)), (sign_at_index hs 25 (8,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 4 1 7 (by decide) (by decide) (by decide), eval_det_at .weakMixed 4 7 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 6 7 8 9 (by decide) ⟨(sign_at_index hs 17 (4,6,9) true (by decide +kernel)), (sign_at_index hs 27 (6,7,9) true (by decide +kernel)), (sign_at_index hs 15 (7,8,9) true (by decide +kernel)), (sign_at_index hs 25 (8,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 4 6 7 (by decide) (by decide) (by decide), eval_det_at .weakMixed 4 7 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 4 8 (by decide) (by decide) (by decide) false (sign_at_index hs 2 (0,4,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 78 (0,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 4 6 (by decide) (by decide) (by decide) true (sign_at_index hs 40 (2,4,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 97 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 81 (3,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 13 (4,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 8 (4,7,8) true (by decide +kernel))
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
      have hf := hsums.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0577 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0577) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  apply N0577_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0577, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 7 1 6 (by decide) ⟨(sign_at_index hs 30 (0,7,6) true (by decide +kernel)), (sign_at_index hs 33 (7,1,6) true (by decide +kernel)), (sign_at_index hs 61 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 7)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 7 8 9 (by decide) ⟨(sign_at_index hs 70 (3,4,8) true (by decide +kernel)), (sign_at_index hs 3 (4,7,8) true (by decide +kernel)), (sign_at_index hs 93 (7,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 76 (3,4,9) true (by decide +kernel)), (sign_at_index hs 1 (4,7,9) true (by decide +kernel)), (sign_at_index hs 95 (7,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 4 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 19 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 85 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 1 7 (by decide) (by decide) (by decide) true (sign_at_index hs 81 (3,1,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0580 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0580) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0580_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0580, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 3 6 7 (by decide) ⟨(sign_at_index hs 92 (0,3,7) true (by decide +kernel)), (sign_at_index hs 39 (3,6,7) true (by decide +kernel)), (sign_at_index hs 37 (6,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 3 8 6 7 (by decide) ⟨(sign_at_index hs 91 (0,3,6) true (by decide +kernel)), (sign_at_index hs 96 (3,8,6) true (by decide +kernel)), (sign_at_index hs 6 (8,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 92 (0,3,7) true (by decide +kernel)), (sign_at_index hs 100 (3,8,7) true (by decide +kernel)), (sign_at_index hs 5 (8,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 3 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 6 7 (by decide) ⟨(sign_at_index hs 70 (2,3,7) true (by decide +kernel)), (sign_at_index hs 39 (3,6,7) true (by decide +kernel)), (sign_at_index hs 38 (6,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 3 6 (by decide) (by decide) (by decide)]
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
  · exact boxFactor_nonneg hbox 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 20 (by decide)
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
        0 2 3 6 7 (by decide) ⟨(sign_at_index hs 69 (0,2,7) true (by decide +kernel)), (sign_at_index hs 70 (2,3,7) true (by decide +kernel)), (sign_at_index hs 39 (3,6,7) true (by decide +kernel)), (sign_at_index hs 37 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 3 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 6 8 1 9 (by decide) ⟨(sign_at_index hs 3 (0,6,9) true (by decide +kernel)), (sign_at_index hs 18 (6,8,9) true (by decide +kernel)), (sign_at_index hs 19 (8,1,9) true (by decide +kernel)), (sign_at_index hs 86 (1,0,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 6 8 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 8 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 3 8 1 7 9 (by decide) ⟨(sign_at_index hs 76 (2,3,8) true (by decide +kernel)), (sign_at_index hs 89 (3,8,1) true (by decide +kernel)), (sign_at_index hs 30 (8,1,2) true (by decide +kernel)), (sign_at_index hs 55 (1,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 70 (2,3,7) true (by decide +kernel)), (sign_at_index hs 100 (3,8,7) true (by decide +kernel)), (sign_at_index hs 99 (8,1,7) true (by decide +kernel)), (sign_at_index hs 94 (1,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 82 (2,3,9) true (by decide +kernel)), (sign_at_index hs 20 (3,8,9) true (by decide +kernel)), (sign_at_index hs 19 (8,1,9) true (by decide +kernel)), (sign_at_index hs 29 (1,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 2 3 8 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 8 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 1 6 8 9 (by decide) ⟨(sign_at_index hs 85 (5,1,9) true (by decide +kernel)), (sign_at_index hs 97 (1,6,9) true (by decide +kernel)), (sign_at_index hs 18 (6,8,9) true (by decide +kernel)), (sign_at_index hs 22 (8,5,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 5 1 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 5 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 8 (by decide) (by decide) (by decide) true (sign_at_index hs 75 (0,2,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 5 8 (by decide) (by decide) (by decide) false (sign_at_index hs 1 (0,5,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 1 8 (by decide) (by decide) (by decide) false (sign_at_index hs 80 (0,1,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 6 (0,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 54 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 93 (2,1,6) true (by decide +kernel))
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
      have hf := hsums.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0581 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0581) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0581_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0581, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 6 7 (by decide) ⟨(sign_at_index hs 74 (2,3,7) true (by decide +kernel)), (sign_at_index hs 43 (3,6,7) true (by decide +kernel)), (sign_at_index hs 42 (6,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        5 1 6 8 9 (by decide) ⟨(sign_at_index hs 83 (5,1,8) true (by decide +kernel)), (sign_at_index hs 99 (1,6,8) true (by decide +kernel)), (sign_at_index hs 13 (6,5,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 89 (5,1,9) true (by decide +kernel)), (sign_at_index hs 101 (1,6,9) true (by decide +kernel)), (sign_at_index hs 6 (6,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 5 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 13 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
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
        0 2 3 6 7 (by decide) ⟨(sign_at_index hs 73 (0,2,7) true (by decide +kernel)), (sign_at_index hs 74 (2,3,7) true (by decide +kernel)), (sign_at_index hs 43 (3,6,7) true (by decide +kernel)), (sign_at_index hs 41 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 3 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 97 (2,1,6) true (by decide +kernel))
  exact List.forall_mem_nil _

theorem geometryN0582 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0582) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0582_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0582, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 8 1 6 9 (by decide) ⟨(sign_at_index hs 4 (0,8,6) true (by decide +kernel)), (sign_at_index hs 93 (8,1,6) true (by decide +kernel)), (sign_at_index hs 66 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 1 (0,8,9) true (by decide +kernel)), (sign_at_index hs 17 (8,1,9) true (by decide +kernel)), (sign_at_index hs 84 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 6 7 (by decide) ⟨(sign_at_index hs 68 (2,3,7) true (by decide +kernel)), (sign_at_index hs 37 (3,6,7) true (by decide +kernel)), (sign_at_index hs 36 (6,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 9 8 (by decide) ⟨(sign_at_index hs 76 (4,5,8) true (by decide +kernel)), (sign_at_index hs 20 (5,9,8) true (by decide +kernel)), (sign_at_index hs 19 (9,4,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 4 5 9 (by decide) (by decide) (by decide)]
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
        0 2 3 6 7 (by decide) ⟨(sign_at_index hs 67 (0,2,7) true (by decide +kernel)), (sign_at_index hs 68 (2,3,7) true (by decide +kernel)), (sign_at_index hs 37 (3,6,7) true (by decide +kernel)), (sign_at_index hs 35 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 3 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 4 5 6 8 (by decide) ⟨(sign_at_index hs 9 (2,4,8) true (by decide +kernel)), (sign_at_index hs 76 (4,5,8) true (by decide +kernel)), (sign_at_index hs 7 (5,6,8) true (by decide +kernel)), (sign_at_index hs 5 (6,2,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 2 4 5 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 1 6 8 9 (by decide) ⟨(sign_at_index hs 83 (5,1,9) true (by decide +kernel)), (sign_at_index hs 95 (1,6,9) true (by decide +kernel)), (sign_at_index hs 16 (6,8,9) true (by decide +kernel)), (sign_at_index hs 20 (8,5,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 5 1 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 5 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 41 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 5 (by decide) (by decide) (by decide) true (sign_at_index hs 43 (0,2,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 49 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 2 (0,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 66 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 1 8 (by decide) (by decide) (by decide) false (sign_at_index hs 78 (0,1,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 84 (0,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 1 (0,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 52 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 62 (2,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 9 (2,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 91 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 57 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 75 (3,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 81 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 88 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 76 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 6 (4,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 11 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 19 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 1 9 (by decide) (by decide) (by decide) true (sign_at_index hs 83 (5,1,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 20 (5,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 17 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 6 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 16 (6,8,9) true (by decide +kernel))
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

end

end Heilbronn.Ten.SixBoundary.ExactHull
