module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData08
public import Heilbronn.Ten.SixBoundary.ExactHull.Tables44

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

theorem geometryN0628 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0628) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0628_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0628, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 6 7 (by decide) ⟨(sign_at_index hs 72 (2,3,7) true (by decide +kernel)), (sign_at_index hs 41 (3,6,7) true (by decide +kernel)), (sign_at_index hs 40 (6,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        4 5 6 8 9 (by decide) ⟨(sign_at_index hs 80 (4,5,8) true (by decide +kernel)), (sign_at_index hs 16 (5,6,8) true (by decide +kernel)), (sign_at_index hs 15 (6,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 86 (4,5,9) true (by decide +kernel)), (sign_at_index hs 6 (5,6,9) true (by decide +kernel)), (sign_at_index hs 5 (6,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 4 5 6 (by decide) (by decide) (by decide)]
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
  · exact boxFactor_nonneg hbox 2 (by decide)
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
        0 2 3 6 7 (by decide) ⟨(sign_at_index hs 71 (0,2,7) true (by decide +kernel)), (sign_at_index hs 72 (2,3,7) true (by decide +kernel)), (sign_at_index hs 41 (3,6,7) true (by decide +kernel)), (sign_at_index hs 39 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 3 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 45 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 70 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 4 (by decide) (by decide) (by decide) true (sign_at_index hs 55 (2,3,4) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 66 (2,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 72 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 95 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 40 (2,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 61 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 41 (3,6,7) true (by decide +kernel))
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
      have hf := hsums.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0631 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0631) : False := by
  have p := q.lower
  have hB : InTriangle (X 1) (b,0) (c,0) (X 0) := ⟨(sign_at_index hs 79 (2,3,7) true (by decide +kernel)), (sign_at_index hs 48 (3,6,7) true (by decide +kernel)), (sign_at_index hs 47 (6,2,7) true (by decide +kernel))⟩
  have hbox := q.narrow_box hP hQ hB
  apply N0631_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsN0631, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 3 8 7 9 (by decide) ⟨(sign_at_index hs 79 (2,3,7) true (by decide +kernel)), (sign_at_index hs 109 (3,8,7) true (by decide +kernel)), (sign_at_index hs 3 (8,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 91 (2,3,9) true (by decide +kernel)), (sign_at_index hs 29 (3,8,9) true (by decide +kernel)), (sign_at_index hs 0 (8,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 3 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0632 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0632) : False := by
  have p := q.lower
  have hB : InTriangle (X 1) (b,0) (c,0) (X 0) := ⟨(sign_at_index hs 81 (2,3,7) true (by decide +kernel)), (sign_at_index hs 50 (3,6,7) true (by decide +kernel)), (sign_at_index hs 49 (6,2,7) true (by decide +kernel))⟩
  have hbox := q.narrow_box hP hQ hB
  obtain ⟨hfloor,hratio,hratio',-⟩ := p.narrow_constraints hP hB
  have hsums := q.diagonal_sums .narrow (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0632_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsN0632, List.forall_mem_cons]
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
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 6 7 (by decide) ⟨(sign_at_index hs 80 (0,2,7) true (by decide +kernel)), (sign_at_index hs 81 (2,3,7) true (by decide +kernel)), (sign_at_index hs 50 (3,6,7) true (by decide +kernel)), (sign_at_index hs 48 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 0 2 3 (by decide) (by decide) (by decide), eval_det_at .narrow 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 3 8 1 7 9 (by decide) ⟨(sign_at_index hs 87 (2,3,8) true (by decide +kernel)), (sign_at_index hs 100 (3,8,1) true (by decide +kernel)), (sign_at_index hs 41 (8,1,2) true (by decide +kernel)), (sign_at_index hs 66 (1,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 81 (2,3,7) true (by decide +kernel)), (sign_at_index hs 111 (3,8,7) true (by decide +kernel)), (sign_at_index hs 110 (8,1,7) true (by decide +kernel)), (sign_at_index hs 105 (1,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 93 (2,3,9) true (by decide +kernel)), (sign_at_index hs 31 (3,8,9) true (by decide +kernel)), (sign_at_index hs 30 (8,1,9) true (by decide +kernel)), (sign_at_index hs 40 (1,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 2 3 8 (by decide) (by decide) (by decide), eval_det_at .narrow 2 8 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 8 7 9 (by decide) ⟨(sign_at_index hs 93 (2,3,9) true (by decide +kernel)), (sign_at_index hs 31 (3,8,9) true (by decide +kernel)), (sign_at_index hs 26 (8,7,9) true (by decide +kernel)), (sign_at_index hs 1 (7,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 2 3 8 (by decide) (by decide) (by decide), eval_det_at .narrow 2 8 7 (by decide) (by decide) (by decide)]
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
  · exact by
      have hf := p.spread_first 0 2 8 1 6 7 (by decide)
        ⟨(sign_at_index hs 86 (0,2,8) true (by decide +kernel)), (sign_at_index hs 41 (2,8,1) true (by decide +kernel)), (sign_at_index hs 91 (8,1,0) true (by decide +kernel)), (sign_at_index hs 57 (1,0,2) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 74 (0,2,6) true (by decide +kernel)), (sign_at_index hs 23 (2,8,6) true (by decide +kernel)), (sign_at_index hs 106 (8,1,6) true (by decide +kernel)), (sign_at_index hs 79 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 80 (0,2,7) true (by decide +kernel)), (sign_at_index hs 5 (2,8,7) true (by decide +kernel)), (sign_at_index hs 110 (8,1,7) true (by decide +kernel)), (sign_at_index hs 85 (1,0,7) true (by decide +kernel))⟩
        (mul_neg_of_neg_of_pos (sign_at_index hs 22 (8,0,6) false (by decide +kernel)) (sign_at_index hs 4 (8,0,7) true (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 104 (2,1,6) true (by decide +kernel)) (sign_at_index hs 105 (2,1,7) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 0) (V 6) (V 7) - sarea (V 8) (V 6) (V 7))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true, Bool.false_eq_true, ite_false]
      rw [eval_det_at .narrow 0 2 8 (by decide) (by decide) (by decide), eval_det_at .narrow 0 8 1 (by decide) (by decide) (by decide), eval_det_at .narrow 0 6 7 (by decide) (by decide) (by decide), eval_det_at .narrow 8 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 54 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 80 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 103 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 79 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 48 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 22 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 65 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 5 7 (by decide) (by decide) (by decide) true (sign_at_index hs 2 (2,5,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 104 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 105 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 49 (2,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 5 (2,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 50 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 90 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 25 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 7 (5,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 1 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 51 (1,6,7) true (by decide +kernel))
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

theorem geometryN0634 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0634) : False := by
  have p := q.lower
  have hB : InTriangle (X 1) (b,0) (c,0) (X 0) := ⟨(sign_at_index hs 75 (2,3,7) true (by decide +kernel)), (sign_at_index hs 44 (3,6,7) true (by decide +kernel)), (sign_at_index hs 43 (6,2,7) true (by decide +kernel))⟩
  have hbox := q.narrow_box hP hQ hB
  obtain ⟨hfloor,hratio,hratio',-⟩ := p.narrow_constraints hP hB
  have hsums := q.diagonal_sums .narrow (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0634_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsN0634, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 6 (by decide) ⟨(sign_at_index hs 11 (0,4,6) true (by decide +kernel)), (sign_at_index hs 33 (4,1,6) true (by decide +kernel)), (sign_at_index hs 73 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 5 1 6 8 (by decide) ⟨(sign_at_index hs 10 (0,5,6) true (by decide +kernel)), (sign_at_index hs 72 (5,1,6) true (by decide +kernel)), (sign_at_index hs 73 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 7 (0,5,8) true (by decide +kernel)), (sign_at_index hs 84 (5,1,8) true (by decide +kernel)), (sign_at_index hs 85 (1,0,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 6 7 (by decide) ⟨(sign_at_index hs 75 (2,3,7) true (by decide +kernel)), (sign_at_index hs 44 (3,6,7) true (by decide +kernel)), (sign_at_index hs 43 (6,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 42 (0,7,6) true (by decide +kernel)) (sign_at_index hs 45 (1,7,6) false (by decide +kernel))
      change _ ≤ (X 1).1-(X 0).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 8 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 16 (0,8,6) true (by decide +kernel)) (sign_at_index hs 100 (1,8,6) false (by decide +kernel))
      change _ ≤ (X 2).1-(X 0).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 9 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 3 (0,9,6) true (by decide +kernel)) (sign_at_index hs 102 (1,9,6) false (by decide +kernel))
      change _ ≤ (X 3).1-(X 0).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (sign_at_index hs 43 (2,7,6) true (by decide +kernel)) (sign_at_index hs 44 (3,7,6) false (by decide +kernel))
      change _ ≤ (X 0).2-(X 1).2 at hf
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
        0 2 3 6 7 (by decide) ⟨(sign_at_index hs 74 (0,2,7) true (by decide +kernel)), (sign_at_index hs 75 (2,3,7) true (by decide +kernel)), (sign_at_index hs 44 (3,6,7) true (by decide +kernel)), (sign_at_index hs 42 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 0 2 3 (by decide) (by decide) (by decide), eval_det_at .narrow 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        4 5 1 6 8 9 (by decide) ⟨(sign_at_index hs 67 (4,5,1) true (by decide +kernel)), (sign_at_index hs 72 (5,1,6) true (by decide +kernel)), (sign_at_index hs 33 (1,6,4) true (by decide +kernel)), (sign_at_index hs 71 (6,4,5) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 83 (4,5,8) true (by decide +kernel)), (sign_at_index hs 84 (5,1,8) true (by decide +kernel)), (sign_at_index hs 100 (1,6,8) true (by decide +kernel)), (sign_at_index hs 18 (6,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 89 (4,5,9) true (by decide +kernel)), (sign_at_index hs 90 (5,1,9) true (by decide +kernel)), (sign_at_index hs 102 (1,6,9) true (by decide +kernel)), (sign_at_index hs 5 (6,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 4 5 1 (by decide) (by decide) (by decide), eval_det_at .narrow 4 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 8 6 9 (by decide) ⟨(sign_at_index hs 89 (4,5,9) true (by decide +kernel)), (sign_at_index hs 27 (5,8,9) true (by decide +kernel)), (sign_at_index hs 21 (8,6,9) true (by decide +kernel)), (sign_at_index hs 5 (6,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 4 5 8 (by decide) (by decide) (by decide), eval_det_at .narrow 4 8 6 (by decide) (by decide) (by decide)]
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
  · exact triangleFactor_nonneg p .narrow 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 48 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 74 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 2 9 (by decide) (by decide) (by decide) true (sign_at_index hs 86 (0,2,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 97 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 3 8 (by decide) (by decide) (by decide) true (sign_at_index hs 39 (0,3,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 73 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 16 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 59 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 75 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 1 (2,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 98 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 99 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 43 (2,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 64 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 4 6 (by decide) (by decide) (by decide) true (sign_at_index hs 70 (3,4,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 4 7 (by decide) (by decide) (by decide) true (sign_at_index hs 76 (3,4,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 88 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 23 (3,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 95 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 44 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 107 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 25 (3,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 5 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 0 (4,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 26 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 84 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 19 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 27 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 7 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 20 (7,8,9) false (by decide +kernel))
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
      have hf := hsums.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0636 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0636) : False := by
  have p := q.lower
  have hB : InTriangle (X 1) (b,0) (c,0) (X 0) := ⟨(sign_at_index hs 65 (2,3,7) true (by decide +kernel)), (sign_at_index hs 34 (3,6,7) true (by decide +kernel)), (sign_at_index hs 33 (6,2,7) true (by decide +kernel))⟩
  have hbox := q.narrow_box hP hQ hB
  obtain ⟨hfloor,-,-,-⟩ := p.narrow_constraints hP hB
  apply N0636_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsN0636, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 5 8 9 (by decide) ⟨(sign_at_index hs 72 (3,4,8) true (by decide +kernel)), (sign_at_index hs 73 (4,5,8) true (by decide +kernel)), (sign_at_index hs 8 (5,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 78 (3,4,9) true (by decide +kernel)), (sign_at_index hs 79 (4,5,9) true (by decide +kernel)), (sign_at_index hs 2 (5,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 3 4 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 4 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 8 (by decide)
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 57 (4,5,1) true (by decide +kernel))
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
  exact List.forall_mem_nil _

theorem geometryN0639 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0639) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0639_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0639, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 3 6 7 (by decide) ⟨(sign_at_index hs 89 (0,3,7) true (by decide +kernel)), (sign_at_index hs 36 (3,6,7) true (by decide +kernel)), (sign_at_index hs 34 (6,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 6 7 (by decide) ⟨(sign_at_index hs 67 (2,3,7) true (by decide +kernel)), (sign_at_index hs 36 (3,6,7) true (by decide +kernel)), (sign_at_index hs 35 (6,2,7) true (by decide +kernel))⟩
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
  · exact boxFactor_nonneg hbox 2 (by decide)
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
        0 2 3 6 7 (by decide) ⟨(sign_at_index hs 66 (0,2,7) true (by decide +kernel)), (sign_at_index hs 67 (2,3,7) true (by decide +kernel)), (sign_at_index hs 36 (3,6,7) true (by decide +kernel)), (sign_at_index hs 34 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 3 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 60 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 88 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 5 6 (by decide) (by decide) (by decide) false (sign_at_index hs 3 (0,5,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 90 (2,1,6) true (by decide +kernel))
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
      have hf := hsums.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

end

end Heilbronn.Ten.SixBoundary.ExactHull
