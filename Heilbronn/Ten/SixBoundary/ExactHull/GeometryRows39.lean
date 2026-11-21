module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData08
public import Heilbronn.Ten.SixBoundary.ExactHull.Tables39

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

theorem geometryN0556 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0556) : False := by
  have p := q.lower
  have hB : InTriangle (X 1) (b,0) (c,0) (X 0) := ⟨(sign_at_index hs 74 (2,3,7) true (by decide +kernel)), (sign_at_index hs 43 (3,6,7) true (by decide +kernel)), (sign_at_index hs 42 (6,2,7) true (by decide +kernel))⟩
  have hbox := q.narrow_box hP hQ hB
  obtain ⟨hfloor,hratio,hratio',-⟩ := p.narrow_constraints hP hB
  have hsums := q.diagonal_sums .narrow (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0556_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsN0556, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 4 1 6 9 (by decide) ⟨(sign_at_index hs 6 (0,4,6) true (by decide +kernel)), (sign_at_index hs 32 (4,1,6) true (by decide +kernel)), (sign_at_index hs 72 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 5 (0,4,9) true (by decide +kernel)), (sign_at_index hs 21 (4,1,9) true (by decide +kernel)), (sign_at_index hs 90 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 6 7 (by decide) ⟨(sign_at_index hs 74 (2,3,7) true (by decide +kernel)), (sign_at_index hs 43 (3,6,7) true (by decide +kernel)), (sign_at_index hs 42 (6,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 1 8 9 (by decide) ⟨(sign_at_index hs 81 (3,4,8) true (by decide +kernel)), (sign_at_index hs 22 (4,1,8) true (by decide +kernel)), (sign_at_index hs 93 (1,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 87 (3,4,9) true (by decide +kernel)), (sign_at_index hs 21 (4,1,9) true (by decide +kernel)), (sign_at_index hs 94 (1,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 3 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 41 (0,7,6) true (by decide +kernel)) (sign_at_index hs 44 (1,7,6) false (by decide +kernel))
      change _ ≤ (X 1).1-(X 0).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 8 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 14 (0,8,6) true (by decide +kernel)) (sign_at_index hs 99 (1,8,6) false (by decide +kernel))
      change _ ≤ (X 2).1-(X 0).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 9 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 9 (0,9,6) true (by decide +kernel)) (sign_at_index hs 101 (1,9,6) false (by decide +kernel))
      change _ ≤ (X 3).1-(X 0).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 13 (0,8,9) true (by decide +kernel)) (sign_at_index hs 23 (1,8,9) false (by decide +kernel))
      change _ ≤ (X 2).1-(X 3).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (sign_at_index hs 42 (2,7,6) true (by decide +kernel)) (sign_at_index hs 43 (3,7,6) false (by decide +kernel))
      change _ ≤ (X 0).2-(X 1).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (sign_at_index hs 2 (2,7,9) true (by decide +kernel)) (sign_at_index hs 106 (3,7,9) false (by decide +kernel))
      change _ ≤ (X 3).2-(X 1).2 at hf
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
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 6 8 9 (by decide) ⟨(sign_at_index hs 88 (4,5,9) true (by decide +kernel)), (sign_at_index hs 12 (5,6,9) true (by decide +kernel)), (sign_at_index hs 20 (6,8,9) true (by decide +kernel)), (sign_at_index hs 25 (8,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 4 5 6 (by decide) (by decide) (by decide), eval_det_at .narrow 4 6 8 (by decide) (by decide) (by decide)]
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
  · exact triangleFactor_nonneg p .narrow 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 47 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 73 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 2 8 (by decide) (by decide) (by decide) true (sign_at_index hs 79 (0,2,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 96 (0,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 72 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 0 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 9 (0,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 58 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 74 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 97 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 2 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 2 (2,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 81 (3,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 94 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 43 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 1 9 (by decide) (by decide) (by decide) true (sign_at_index hs 21 (4,1,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 16 (4,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 11 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 4 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 25 (4,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 83 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 12 (5,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 5 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (5,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 23 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 6 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 27 (6,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .narrow 6 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 20 (6,8,9) true (by decide +kernel))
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

theorem geometryN0557 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0557) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0557_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0557, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 4 1 6 9 (by decide) ⟨(sign_at_index hs 11 (0,4,6) true (by decide +kernel)), (sign_at_index hs 37 (4,1,6) true (by decide +kernel)), (sign_at_index hs 77 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 10 (0,4,9) true (by decide +kernel)), (sign_at_index hs 26 (4,1,9) true (by decide +kernel)), (sign_at_index hs 95 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 8 1 6 9 (by decide) ⟨(sign_at_index hs 19 (0,8,6) true (by decide +kernel)), (sign_at_index hs 104 (8,1,6) true (by decide +kernel)), (sign_at_index hs 77 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 18 (0,8,9) true (by decide +kernel)), (sign_at_index hs 28 (8,1,9) true (by decide +kernel)), (sign_at_index hs 95 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 6 7 (by decide) ⟨(sign_at_index hs 79 (2,3,7) true (by decide +kernel)), (sign_at_index hs 48 (3,6,7) true (by decide +kernel)), (sign_at_index hs 47 (6,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 8 1 7 9 (by decide) ⟨(sign_at_index hs 4 (2,8,7) true (by decide +kernel)), (sign_at_index hs 108 (8,1,7) true (by decide +kernel)), (sign_at_index hs 103 (1,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 24 (2,8,9) true (by decide +kernel)), (sign_at_index hs 28 (8,1,9) true (by decide +kernel)), (sign_at_index hs 38 (1,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 9 1 7 (by decide) ⟨(sign_at_index hs 7 (2,9,7) true (by decide +kernel)), (sign_at_index hs 110 (9,1,7) true (by decide +kernel)), (sign_at_index hs 103 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 9 6 7 (by decide) ⟨(sign_at_index hs 7 (2,9,7) true (by decide +kernel)), (sign_at_index hs 32 (9,6,7) true (by decide +kernel)), (sign_at_index hs 47 (6,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 6) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 9 8 (by decide) ⟨(sign_at_index hs 86 (3,4,8) true (by decide +kernel)), (sign_at_index hs 30 (4,9,8) true (by decide +kernel)), (sign_at_index hs 29 (9,3,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 4 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 7 9 (by decide) ⟨(sign_at_index hs 93 (4,5,9) true (by decide +kernel)), (sign_at_index hs 9 (5,7,9) true (by decide +kernel)), (sign_at_index hs 8 (7,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 4 5 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 1 6 9 (by decide) ⟨(sign_at_index hs 26 (4,1,9) true (by decide +kernel)), (sign_at_index hs 106 (1,6,9) true (by decide +kernel)), (sign_at_index hs 16 (6,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 4 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 7 8 9 (by decide) ⟨(sign_at_index hs 9 (5,7,9) true (by decide +kernel)), (sign_at_index hs 23 (7,8,9) true (by decide +kernel)), (sign_at_index hs 31 (8,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 5 7 8 (by decide) (by decide) (by decide)]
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
        0 2 3 6 7 (by decide) ⟨(sign_at_index hs 78 (0,2,7) true (by decide +kernel)), (sign_at_index hs 79 (2,3,7) true (by decide +kernel)), (sign_at_index hs 48 (3,6,7) true (by decide +kernel)), (sign_at_index hs 46 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 3 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 7 1 6 (by decide) ⟨(sign_at_index hs 72 (0,2,6) true (by decide +kernel)), (sign_at_index hs 47 (2,7,6) true (by decide +kernel)), (sign_at_index hs 49 (7,1,6) true (by decide +kernel)), (sign_at_index hs 77 (1,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 7 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 7 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 8 9 7 (by decide) ⟨(sign_at_index hs 78 (0,2,7) true (by decide +kernel)), (sign_at_index hs 4 (2,8,7) true (by decide +kernel)), (sign_at_index hs 23 (8,9,7) true (by decide +kernel)), (sign_at_index hs 6 (9,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 8 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 8 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 9 6 7 (by decide) ⟨(sign_at_index hs 78 (0,2,7) true (by decide +kernel)), (sign_at_index hs 7 (2,9,7) true (by decide +kernel)), (sign_at_index hs 32 (9,6,7) true (by decide +kernel)), (sign_at_index hs 46 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 9 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        3 4 5 7 8 9 (by decide) ⟨(sign_at_index hs 68 (3,4,5) true (by decide +kernel)), (sign_at_index hs 81 (4,5,7) true (by decide +kernel)), (sign_at_index hs 40 (5,7,3) true (by decide +kernel)), (sign_at_index hs 80 (7,3,4) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 86 (3,4,8) true (by decide +kernel)), (sign_at_index hs 87 (4,5,8) true (by decide +kernel)), (sign_at_index hs 3 (5,7,8) true (by decide +kernel)), (sign_at_index hs 109 (7,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 92 (3,4,9) true (by decide +kernel)), (sign_at_index hs 93 (4,5,9) true (by decide +kernel)), (sign_at_index hs 9 (5,7,9) true (by decide +kernel)), (sign_at_index hs 111 (7,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 4 5 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 5 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        3 4 1 6 8 9 (by decide) ⟨(sign_at_index hs 69 (3,4,1) true (by decide +kernel)), (sign_at_index hs 37 (4,1,6) true (by decide +kernel)), (sign_at_index hs 96 (1,6,3) true (by decide +kernel)), (sign_at_index hs 74 (6,3,4) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 86 (3,4,8) true (by decide +kernel)), (sign_at_index hs 27 (4,1,8) true (by decide +kernel)), (sign_at_index hs 104 (1,6,8) true (by decide +kernel)), (sign_at_index hs 105 (6,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 92 (3,4,9) true (by decide +kernel)), (sign_at_index hs 26 (4,1,9) true (by decide +kernel)), (sign_at_index hs 106 (1,6,9) true (by decide +kernel)), (sign_at_index hs 107 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 3 4 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 3 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 6 9 (by decide) ⟨(sign_at_index hs 93 (4,5,9) true (by decide +kernel)), (sign_at_index hs 94 (5,1,9) true (by decide +kernel)), (sign_at_index hs 106 (1,6,9) true (by decide +kernel)), (sign_at_index hs 16 (6,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 4 5 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 4 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 6 8 9 (by decide) ⟨(sign_at_index hs 93 (4,5,9) true (by decide +kernel)), (sign_at_index hs 17 (5,6,9) true (by decide +kernel)), (sign_at_index hs 25 (6,8,9) true (by decide +kernel)), (sign_at_index hs 30 (8,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 4 5 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 4 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_first 0 2 9 1 6 7 (by decide)
        ⟨(sign_at_index hs 90 (0,2,9) true (by decide +kernel)), (sign_at_index hs 38 (2,9,1) true (by decide +kernel)), (sign_at_index hs 95 (9,1,0) true (by decide +kernel)), (sign_at_index hs 55 (1,0,2) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 72 (0,2,6) true (by decide +kernel)), (sign_at_index hs 15 (2,9,6) true (by decide +kernel)), (sign_at_index hs 106 (9,1,6) true (by decide +kernel)), (sign_at_index hs 77 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 78 (0,2,7) true (by decide +kernel)), (sign_at_index hs 7 (2,9,7) true (by decide +kernel)), (sign_at_index hs 110 (9,1,7) true (by decide +kernel)), (sign_at_index hs 83 (1,0,7) true (by decide +kernel))⟩
        (mul_neg_of_neg_of_pos (sign_at_index hs 14 (9,0,6) false (by decide +kernel)) (sign_at_index hs 6 (9,0,7) true (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 102 (2,1,6) true (by decide +kernel)) (sign_at_index hs 103 (2,1,7) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 0) (V 6) (V 7) - sarea (V 9) (V 6) (V 7))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true, Bool.false_eq_true, ite_false]
      rw [eval_det_at .weakMixed 0 2 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 9 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 6 7 (by decide) (by decide) (by decide), eval_det_at .weakMixed 9 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 0 2 9 1 6 7 (by decide)
        ⟨(sign_at_index hs 90 (0,2,9) true (by decide +kernel)), (sign_at_index hs 38 (2,9,1) true (by decide +kernel)), (sign_at_index hs 95 (9,1,0) true (by decide +kernel)), (sign_at_index hs 55 (1,0,2) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 72 (0,2,6) true (by decide +kernel)), (sign_at_index hs 15 (2,9,6) true (by decide +kernel)), (sign_at_index hs 106 (9,1,6) true (by decide +kernel)), (sign_at_index hs 77 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 78 (0,2,7) true (by decide +kernel)), (sign_at_index hs 7 (2,9,7) true (by decide +kernel)), (sign_at_index hs 110 (9,1,7) true (by decide +kernel)), (sign_at_index hs 83 (1,0,7) true (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (sign_at_index hs 102 (2,1,6) true (by decide +kernel)) (sign_at_index hs 103 (2,1,7) false (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 14 (0,9,6) true (by decide +kernel)) (sign_at_index hs 6 (0,9,7) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 2) (V 6) (V 7) - sarea (V 1) (V 6) (V 7))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .weakMixed 0 2 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 9 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 6 7 (by decide) (by decide) (by decide), eval_det_at .weakMixed 1 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 52 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 9 (by decide) (by decide) (by decide) true (sign_at_index hs 90 (0,2,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 5 7 (by decide) (by decide) (by decide) false (sign_at_index hs 2 (0,5,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 77 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 46 (0,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 19 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 6 (0,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 63 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 73 (2,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 79 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 9 (by decide) (by decide) (by decide) true (sign_at_index hs 91 (2,3,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 4 7 (by decide) (by decide) (by decide) true (sign_at_index hs 5 (2,4,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 102 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 103 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 47 (2,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 20 (2,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (2,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 7 (2,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 86 (3,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 48 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 111 (3,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 71 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 87 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 1 9 (by decide) (by decide) (by decide) true (sign_at_index hs 26 (4,1,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 50 (4,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 21 (4,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 16 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 8 (4,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 30 (4,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 76 (5,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 88 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 17 (5,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 9 (5,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 31 (5,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 49 (1,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 110 (1,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 28 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 6 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 25 (6,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 7 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 23 (7,8,9) true (by decide +kernel))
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

theorem geometryN0558 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0558) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0558_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0558, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 6 7 (by decide) ⟨(sign_at_index hs 78 (2,3,7) true (by decide +kernel)), (sign_at_index hs 47 (3,6,7) true (by decide +kernel)), (sign_at_index hs 46 (6,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 5 6 7 9 (by decide) ⟨(sign_at_index hs 1 (2,5,7) true (by decide +kernel)), (sign_at_index hs 50 (5,6,7) true (by decide +kernel)), (sign_at_index hs 46 (6,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (2,5,9) true (by decide +kernel)), (sign_at_index hs 16 (5,6,9) true (by decide +kernel)), (sign_at_index hs 14 (6,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 8 1 7 9 (by decide) ⟨(sign_at_index hs 3 (2,8,7) true (by decide +kernel)), (sign_at_index hs 107 (8,1,7) true (by decide +kernel)), (sign_at_index hs 102 (1,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 23 (2,8,9) true (by decide +kernel)), (sign_at_index hs 27 (8,1,9) true (by decide +kernel)), (sign_at_index hs 37 (1,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 6 9 (by decide) ⟨(sign_at_index hs 92 (4,5,9) true (by decide +kernel)), (sign_at_index hs 16 (5,6,9) true (by decide +kernel)), (sign_at_index hs 15 (6,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 4 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 1 6 9 (by decide) ⟨(sign_at_index hs 25 (4,1,9) true (by decide +kernel)), (sign_at_index hs 105 (1,6,9) true (by decide +kernel)), (sign_at_index hs 15 (6,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 4 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 6 8 9 (by decide) ⟨(sign_at_index hs 16 (5,6,9) true (by decide +kernel)), (sign_at_index hs 24 (6,8,9) true (by decide +kernel)), (sign_at_index hs 30 (8,5,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 5 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        1 6 8 9 (by decide) ⟨(sign_at_index hs 105 (1,6,9) true (by decide +kernel)), (sign_at_index hs 24 (6,8,9) true (by decide +kernel)), (sign_at_index hs 27 (8,1,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 1 6 8 (by decide) (by decide) (by decide)]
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
  · exact boxFactor_nonneg hbox 13 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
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
  · exact boxFactor_nonneg hbox 9 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hmix.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 4 9 6 7 (by decide) ⟨(sign_at_index hs 4 (2,4,7) true (by decide +kernel)), (sign_at_index hs 7 (4,9,7) true (by decide +kernel)), (sign_at_index hs 31 (9,6,7) true (by decide +kernel)), (sign_at_index hs 46 (6,2,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 2 4 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 9 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 9 1 6 7 (by decide) ⟨(sign_at_index hs 6 (2,9,7) true (by decide +kernel)), (sign_at_index hs 109 (9,1,7) true (by decide +kernel)), (sign_at_index hs 48 (1,6,7) true (by decide +kernel)), (sign_at_index hs 46 (6,2,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 2 9 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 2 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 6 8 9 (by decide) ⟨(sign_at_index hs 92 (4,5,9) true (by decide +kernel)), (sign_at_index hs 16 (5,6,9) true (by decide +kernel)), (sign_at_index hs 24 (6,8,9) true (by decide +kernel)), (sign_at_index hs 29 (8,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 4 5 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 4 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 1 6 8 9 (by decide) ⟨(sign_at_index hs 25 (4,1,9) true (by decide +kernel)), (sign_at_index hs 105 (1,6,9) true (by decide +kernel)), (sign_at_index hs 24 (6,8,9) true (by decide +kernel)), (sign_at_index hs 29 (8,4,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 4 1 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 4 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_first 0 2 9 1 6 7 (by decide)
        ⟨(sign_at_index hs 89 (0,2,9) true (by decide +kernel)), (sign_at_index hs 37 (2,9,1) true (by decide +kernel)), (sign_at_index hs 94 (9,1,0) true (by decide +kernel)), (sign_at_index hs 54 (1,0,2) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 71 (0,2,6) true (by decide +kernel)), (sign_at_index hs 14 (2,9,6) true (by decide +kernel)), (sign_at_index hs 105 (9,1,6) true (by decide +kernel)), (sign_at_index hs 76 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 77 (0,2,7) true (by decide +kernel)), (sign_at_index hs 6 (2,9,7) true (by decide +kernel)), (sign_at_index hs 109 (9,1,7) true (by decide +kernel)), (sign_at_index hs 82 (1,0,7) true (by decide +kernel))⟩
        (mul_neg_of_neg_of_pos (sign_at_index hs 13 (9,0,6) false (by decide +kernel)) (sign_at_index hs 5 (9,0,7) true (by decide +kernel))) (mul_neg_of_pos_of_neg (sign_at_index hs 101 (2,1,6) true (by decide +kernel)) (sign_at_index hs 102 (2,1,7) false (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 0) (V 6) (V 7) - sarea (V 9) (V 6) (V 7))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true, Bool.false_eq_true, ite_false]
      rw [eval_det_at .weakMixed 0 2 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 9 1 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 6 7 (by decide) (by decide) (by decide), eval_det_at .weakMixed 9 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 51 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 76 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 62 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 78 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 4 6 (by decide) (by decide) (by decide) true (sign_at_index hs 44 (2,4,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 101 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 102 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 46 (2,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 6 (2,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 23 (2,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 67 (3,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 85 (3,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 47 (3,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 86 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 26 (4,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 1 9 (by decide) (by decide) (by decide) true (sign_at_index hs 25 (4,1,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 20 (4,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 15 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 16 (5,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 48 (1,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 27 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 6 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 24 (6,8,9) true (by decide +kernel))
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
      have hf := hsums.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.1
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0561 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0561) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0561_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0561, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 4 1 6 9 (by decide) ⟨(sign_at_index hs 3 (0,4,6) true (by decide +kernel)), (sign_at_index hs 32 (4,1,6) true (by decide +kernel)), (sign_at_index hs 72 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 1 (0,4,9) true (by decide +kernel)), (sign_at_index hs 21 (4,1,9) true (by decide +kernel)), (sign_at_index hs 90 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 5 1 6 9 (by decide) ⟨(sign_at_index hs 2 (0,5,6) true (by decide +kernel)), (sign_at_index hs 71 (5,1,6) true (by decide +kernel)), (sign_at_index hs 72 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 0 (0,5,9) true (by decide +kernel)), (sign_at_index hs 89 (5,1,9) true (by decide +kernel)), (sign_at_index hs 90 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 8 1 6 9 (by decide) ⟨(sign_at_index hs 14 (0,8,6) true (by decide +kernel)), (sign_at_index hs 99 (8,1,6) true (by decide +kernel)), (sign_at_index hs 72 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 13 (0,8,9) true (by decide +kernel)), (sign_at_index hs 23 (8,1,9) true (by decide +kernel)), (sign_at_index hs 90 (1,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 9 1 6 (by decide) ⟨(sign_at_index hs 9 (0,9,6) true (by decide +kernel)), (sign_at_index hs 101 (9,1,6) true (by decide +kernel)), (sign_at_index hs 72 (1,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 0 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 1 8 9 (by decide) ⟨(sign_at_index hs 81 (3,4,8) true (by decide +kernel)), (sign_at_index hs 22 (4,1,8) true (by decide +kernel)), (sign_at_index hs 93 (1,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 87 (3,4,9) true (by decide +kernel)), (sign_at_index hs 21 (4,1,9) true (by decide +kernel)), (sign_at_index hs 94 (1,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 5 1 9 (by decide) ⟨(sign_at_index hs 5 (3,5,9) true (by decide +kernel)), (sign_at_index hs 89 (5,1,9) true (by decide +kernel)), (sign_at_index hs 94 (1,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 3 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        1 6 8 9 (by decide) ⟨(sign_at_index hs 101 (1,6,9) true (by decide +kernel)), (sign_at_index hs 20 (6,8,9) true (by decide +kernel)), (sign_at_index hs 23 (8,1,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 1 6 8 (by decide) (by decide) (by decide)]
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
        0 2 3 6 7 (by decide) ⟨(sign_at_index hs 73 (0,2,7) true (by decide +kernel)), (sign_at_index hs 74 (2,3,7) true (by decide +kernel)), (sign_at_index hs 43 (3,6,7) true (by decide +kernel)), (sign_at_index hs 41 (6,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 3 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 9 1 6 (by decide) ⟨(sign_at_index hs 67 (0,2,6) true (by decide +kernel)), (sign_at_index hs 10 (2,9,6) true (by decide +kernel)), (sign_at_index hs 101 (9,1,6) true (by decide +kernel)), (sign_at_index hs 72 (1,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 0 2 9 (by decide) (by decide) (by decide), eval_det_at .weakMixed 0 9 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 1 6 8 9 (by decide) ⟨(sign_at_index hs 89 (5,1,9) true (by decide +kernel)), (sign_at_index hs 101 (1,6,9) true (by decide +kernel)), (sign_at_index hs 20 (6,8,9) true (by decide +kernel)), (sign_at_index hs 26 (8,5,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .weakMixed 5 1 6 (by decide) (by decide) (by decide), eval_det_at .weakMixed 5 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 47 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 67 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 54 (0,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 55 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 0 (0,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 1 6 (by decide) (by decide) (by decide) false (sign_at_index hs 72 (0,1,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 14 (0,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 9 (0,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 0 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 13 (0,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 8 (2,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 97 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 1 9 (by decide) (by decide) (by decide) false (sign_at_index hs 94 (3,1,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 66 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 82 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 22 (4,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 1 9 (by decide) (by decide) (by decide) true (sign_at_index hs 21 (4,1,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 16 (4,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 4 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 11 (4,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 5 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 12 (5,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 101 (1,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 23 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 6 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 20 (6,8,9) true (by decide +kernel))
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

theorem geometryN0568 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0568) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  apply N0568_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0568, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 3 4 7 8 (by decide) ⟨(sign_at_index hs 78 (2,3,7) true (by decide +kernel)), (sign_at_index hs 79 (3,4,7) true (by decide +kernel)), (sign_at_index hs 6 (4,2,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 84 (2,3,8) true (by decide +kernel)), (sign_at_index hs 85 (3,4,8) true (by decide +kernel)), (sign_at_index hs 1 (4,2,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 3 4 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryN0569 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0569) : False := by
  have p := q.lower
  have hbox := q.weak_mixed_box hP hQ
  have hfloor : (837/1000 : ℝ) ≤ h*c :=
    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans
      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)
  have hsums := q.diagonal_sums .weakMixed (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply N0569_false (unitCoordinates .weakMixed z) (unitCoordinates_mem hbox)
  simp only [factorsN0569, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 7 (by decide) ⟨(sign_at_index hs 75 (2,3,7) true (by decide +kernel)), (sign_at_index hs 36 (3,5,7) true (by decide +kernel)), (sign_at_index hs 3 (5,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        4 6 7 8 9 (by decide) ⟨(sign_at_index hs 14 (4,6,8) true (by decide +kernel)), (sign_at_index hs 29 (6,7,8) true (by decide +kernel)), (sign_at_index hs 9 (7,4,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 18 (4,6,9) true (by decide +kernel)), (sign_at_index hs 28 (6,7,9) true (by decide +kernel)), (sign_at_index hs 6 (7,4,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .weakMixed 4 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 12 (by decide)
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
  · exact triangleFactor_nonneg p .weakMixed 2 3 7 (by decide) (by decide) (by decide) true (sign_at_index hs 75 (2,3,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 2 1 6 (by decide) (by decide) (by decide) true (sign_at_index hs 98 (2,1,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .weakMixed 3 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 44 (3,6,7) true (by decide +kernel))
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

end

end Heilbronn.Ten.SixBoundary.ExactHull
