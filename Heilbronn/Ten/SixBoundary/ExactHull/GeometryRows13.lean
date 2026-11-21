module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData01
public import Heilbronn.Ten.SixBoundary.ExactHull.Tables13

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

theorem geometryN0202 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0202) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0202_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0202, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 3 4 6 9 (by decide) ⟨(sign_at_index hs 73 (2,3,6) true (by decide +kernel)), (sign_at_index hs 74 (3,4,6) true (by decide +kernel)), (sign_at_index hs 13 (4,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 91 (2,3,9) true (by decide +kernel)), (sign_at_index hs 92 (3,4,9) true (by decide +kernel)), (sign_at_index hs 9 (4,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 4 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 6 (by decide) ⟨(sign_at_index hs 73 (2,3,6) true (by decide +kernel)), (sign_at_index hs 43 (3,5,6) true (by decide +kernel)), (sign_at_index hs 12 (5,2,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 6 9 (by decide) ⟨(sign_at_index hs 92 (3,4,9) true (by decide +kernel)), (sign_at_index hs 21 (4,6,9) true (by decide +kernel)), (sign_at_index hs 107 (6,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 1 7 8 (by decide) ⟨(sign_at_index hs 88 (5,1,8) true (by decide +kernel)), (sign_at_index hs 108 (1,7,8) true (by decide +kernel)), (sign_at_index hs 3 (7,5,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 46 (0,6,7) true (by decide +kernel)) (sign_at_index hs 49 (1,6,7) false (by decide +kernel))
      change _ ≤ (X 0).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 4 (0,9,7) true (by decide +kernel)) (sign_at_index hs 110 (1,9,7) false (by decide +kernel))
      change _ ≤ (X 3).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (sign_at_index hs 47 (2,6,7) true (by decide +kernel)) (sign_at_index hs 48 (3,6,7) false (by decide +kernel))
      change _ ≤ (X 1).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (sign_at_index hs 25 (2,6,8) true (by decide +kernel)) (sign_at_index hs 105 (3,6,8) false (by decide +kernel))
      change _ ≤ (X 2).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (sign_at_index hs 20 (2,6,9) true (by decide +kernel)) (sign_at_index hs 107 (3,6,9) false (by decide +kernel))
      change _ ≤ (X 3).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (sign_at_index hs 1 (2,7,8) true (by decide +kernel)) (sign_at_index hs 109 (3,7,8) false (by decide +kernel))
      change _ ≤ (X 2).2-(X 1).2 at hf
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
        0 2 3 7 6 (by decide) ⟨(sign_at_index hs 72 (0,2,6) true (by decide +kernel)), (sign_at_index hs 73 (2,3,6) true (by decide +kernel)), (sign_at_index hs 48 (3,7,6) true (by decide +kernel)), (sign_at_index hs 46 (7,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 9 6 (by decide) ⟨(sign_at_index hs 72 (0,2,6) true (by decide +kernel)), (sign_at_index hs 73 (2,3,6) true (by decide +kernel)), (sign_at_index hs 107 (3,9,6) true (by decide +kernel)), (sign_at_index hs 19 (9,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 6 8 7 (by decide) ⟨(sign_at_index hs 78 (0,2,7) true (by decide +kernel)), (sign_at_index hs 47 (2,6,7) true (by decide +kernel)), (sign_at_index hs 37 (6,8,7) true (by decide +kernel)), (sign_at_index hs 0 (8,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 6 (by decide) (by decide) (by decide), eval_det_at .central 0 6 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 3 9 7 6 (by decide) ⟨(sign_at_index hs 100 (0,3,6) true (by decide +kernel)), (sign_at_index hs 107 (3,9,6) true (by decide +kernel)), (sign_at_index hs 36 (9,7,6) true (by decide +kernel)), (sign_at_index hs 46 (7,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 3 9 (by decide) (by decide) (by decide), eval_det_at .central 0 9 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 6 9 (by decide) ⟨(sign_at_index hs 92 (3,4,9) true (by decide +kernel)), (sign_at_index hs 93 (4,5,9) true (by decide +kernel)), (sign_at_index hs 22 (5,6,9) true (by decide +kernel)), (sign_at_index hs 107 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 7 6 9 (by decide) ⟨(sign_at_index hs 92 (3,4,9) true (by decide +kernel)), (sign_at_index hs 6 (4,7,9) true (by decide +kernel)), (sign_at_index hs 36 (7,6,9) true (by decide +kernel)), (sign_at_index hs 107 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 7 (by decide) (by decide) (by decide), eval_det_at .central 3 7 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 1 7 6 8 (by decide) ⟨(sign_at_index hs 88 (5,1,8) true (by decide +kernel)), (sign_at_index hs 108 (1,7,8) true (by decide +kernel)), (sign_at_index hs 37 (7,6,8) true (by decide +kernel)), (sign_at_index hs 27 (6,5,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide), eval_det_at .central 5 7 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 1 (by decide) (by decide) (by decide) true (sign_at_index hs 55 (0,2,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 72 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 78 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 100 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 5 (by decide) (by decide) (by decide) true (sign_at_index hs 59 (0,4,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 60 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 6 7 (by decide) (by decide) (by decide) true (sign_at_index hs 46 (0,6,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 63 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 20 (2,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 1 (2,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 92 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 48 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 107 (3,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 71 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 87 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 93 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 21 (4,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 88 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 22 (5,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 3 (5,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 49 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 32 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 6 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 37 (6,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 6 7 9 (by decide) (by decide) (by decide) false (sign_at_index hs 36 (6,7,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 7 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 28 (7,8,9) false (by decide +kernel))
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

theorem geometryN0205 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0205) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', hprod⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0205_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0205, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 2 8 7 (by decide) ⟨(sign_at_index hs 82 (0,2,7) true (by decide +kernel)), (sign_at_index hs 5 (2,8,7) true (by decide +kernel)), (sign_at_index hs 4 (8,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 2 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 3 1 6 7 (by decide) ⟨(sign_at_index hs 104 (0,3,6) true (by decide +kernel)), (sign_at_index hs 100 (3,1,6) true (by decide +kernel)), (sign_at_index hs 81 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 105 (0,3,7) true (by decide +kernel)), (sign_at_index hs 101 (3,1,7) true (by decide +kernel)), (sign_at_index hs 87 (1,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 3 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 3 7 6 (by decide) ⟨(sign_at_index hs 104 (0,3,6) true (by decide +kernel)), (sign_at_index hs 52 (3,7,6) true (by decide +kernel)), (sign_at_index hs 50 (7,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 3 8 6 7 (by decide) ⟨(sign_at_index hs 104 (0,3,6) true (by decide +kernel)), (sign_at_index hs 109 (3,8,6) true (by decide +kernel)), (sign_at_index hs 28 (8,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 105 (0,3,7) true (by decide +kernel)), (sign_at_index hs 113 (3,8,7) true (by decide +kernel)), (sign_at_index hs 4 (8,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 3 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 3 4 6 9 (by decide) ⟨(sign_at_index hs 77 (2,3,6) true (by decide +kernel)), (sign_at_index hs 78 (3,4,6) true (by decide +kernel)), (sign_at_index hs 17 (4,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 95 (2,3,9) true (by decide +kernel)), (sign_at_index hs 96 (3,4,9) true (by decide +kernel)), (sign_at_index hs 13 (4,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 4 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 6 (by decide) ⟨(sign_at_index hs 77 (2,3,6) true (by decide +kernel)), (sign_at_index hs 47 (3,5,6) true (by decide +kernel)), (sign_at_index hs 16 (5,2,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 8 1 7 (by decide) ⟨(sign_at_index hs 5 (2,8,7) true (by decide +kernel)), (sign_at_index hs 112 (8,1,7) true (by decide +kernel)), (sign_at_index hs 107 (1,2,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 8)] at hf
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
        0 2 3 7 6 (by decide) ⟨(sign_at_index hs 76 (0,2,6) true (by decide +kernel)), (sign_at_index hs 77 (2,3,6) true (by decide +kernel)), (sign_at_index hs 52 (3,7,6) true (by decide +kernel)), (sign_at_index hs 50 (7,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 2 5 1 7 8 (by decide) ⟨(sign_at_index hs 58 (0,2,5) true (by decide +kernel)), (sign_at_index hs 71 (2,5,1) true (by decide +kernel)), (sign_at_index hs 65 (5,1,0) true (by decide +kernel)), (sign_at_index hs 59 (1,0,2) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 82 (0,2,7) true (by decide +kernel)), (sign_at_index hs 2 (2,5,7) true (by decide +kernel)), (sign_at_index hs 86 (5,1,7) true (by decide +kernel)), (sign_at_index hs 87 (1,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 88 (0,2,8) true (by decide +kernel)), (sign_at_index hs 0 (2,5,8) true (by decide +kernel)), (sign_at_index hs 92 (5,1,8) true (by decide +kernel)), (sign_at_index hs 93 (1,0,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 5 (by decide) (by decide) (by decide), eval_det_at .central 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 3 4 5 6 9 (by decide) ⟨(sign_at_index hs 66 (2,3,4) true (by decide +kernel)), (sign_at_index hs 72 (3,4,5) true (by decide +kernel)), (sign_at_index hs 69 (4,5,2) true (by decide +kernel)), (sign_at_index hs 67 (5,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 77 (2,3,6) true (by decide +kernel)), (sign_at_index hs 78 (3,4,6) true (by decide +kernel)), (sign_at_index hs 79 (4,5,6) true (by decide +kernel)), (sign_at_index hs 16 (5,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 95 (2,3,9) true (by decide +kernel)), (sign_at_index hs 96 (3,4,9) true (by decide +kernel)), (sign_at_index hs 97 (4,5,9) true (by decide +kernel)), (sign_at_index hs 12 (5,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 3 4 (by decide) (by decide) (by decide), eval_det_at .central 2 4 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 8 9 (by decide) ⟨(sign_at_index hs 96 (3,4,9) true (by decide +kernel)), (sign_at_index hs 97 (4,5,9) true (by decide +kernel)), (sign_at_index hs 39 (5,8,9) true (by decide +kernel)), (sign_at_index hs 37 (8,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 56 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 4 (0,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 4 7 (by decide) (by decide) (by decide) true (sign_at_index hs 3 (2,4,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 1 (2,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 5 7 (by decide) (by decide) (by decide) true (sign_at_index hs 2 (2,5,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 0 (2,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 5 (2,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 27 (3,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 7 (by decide) (by decide) (by decide) true (sign_at_index hs 85 (4,5,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 91 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 6 (4,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 92 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 7 (5,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 112 (1,7,8) true (by decide +kernel))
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
  exact List.forall_mem_nil _

theorem geometryN0209 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0209) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0209_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0209, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 4 1 7 8 (by decide) ⟨(sign_at_index hs 5 (0,4,7) true (by decide +kernel)), (sign_at_index hs 45 (4,1,7) true (by decide +kernel)), (sign_at_index hs 90 (1,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 1 (0,4,8) true (by decide +kernel)), (sign_at_index hs 6 (4,1,8) true (by decide +kernel)), (sign_at_index hs 96 (1,0,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 6 9 (by decide) ⟨(sign_at_index hs 99 (3,4,9) true (by decide +kernel)), (sign_at_index hs 28 (4,6,9) true (by decide +kernel)), (sign_at_index hs 114 (6,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 4 7 8 9 (by decide) ⟨(sign_at_index hs 93 (3,4,8) true (by decide +kernel)), (sign_at_index hs 9 (4,7,8) true (by decide +kernel)), (sign_at_index hs 116 (7,3,8) true (by decide +kernel))⟩ ⟨(sign_at_index hs 99 (3,4,9) true (by decide +kernel)), (sign_at_index hs 13 (4,7,9) true (by decide +kernel)), (sign_at_index hs 118 (7,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 1 9 8 (by decide) ⟨(sign_at_index hs 95 (5,1,8) true (by decide +kernel)), (sign_at_index hs 39 (1,9,8) true (by decide +kernel)), (sign_at_index hs 42 (9,5,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 53 (0,6,7) true (by decide +kernel)) (sign_at_index hs 56 (1,6,7) false (by decide +kernel))
      change _ ≤ (X 0).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 8 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 7 (0,8,7) true (by decide +kernel)) (sign_at_index hs 115 (1,8,7) false (by decide +kernel))
      change _ ≤ (X 2).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 11 (0,9,7) true (by decide +kernel)) (sign_at_index hs 117 (1,9,7) false (by decide +kernel))
      change _ ≤ (X 3).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (sign_at_index hs 54 (2,6,7) true (by decide +kernel)) (sign_at_index hs 55 (3,6,7) false (by decide +kernel))
      change _ ≤ (X 1).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (sign_at_index hs 32 (2,6,8) true (by decide +kernel)) (sign_at_index hs 112 (3,6,8) false (by decide +kernel))
      change _ ≤ (X 2).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (sign_at_index hs 27 (2,6,9) true (by decide +kernel)) (sign_at_index hs 114 (3,6,9) false (by decide +kernel))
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
        0 2 3 9 6 (by decide) ⟨(sign_at_index hs 79 (0,2,6) true (by decide +kernel)), (sign_at_index hs 80 (2,3,6) true (by decide +kernel)), (sign_at_index hs 114 (3,9,6) true (by decide +kernel)), (sign_at_index hs 26 (9,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 6 9 (by decide) ⟨(sign_at_index hs 99 (3,4,9) true (by decide +kernel)), (sign_at_index hs 100 (4,5,9) true (by decide +kernel)), (sign_at_index hs 29 (5,6,9) true (by decide +kernel)), (sign_at_index hs 114 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 8 9 (by decide) ⟨(sign_at_index hs 99 (3,4,9) true (by decide +kernel)), (sign_at_index hs 100 (4,5,9) true (by decide +kernel)), (sign_at_index hs 42 (5,8,9) true (by decide +kernel)), (sign_at_index hs 40 (8,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 9 8 (by decide) ⟨(sign_at_index hs 94 (4,5,8) true (by decide +kernel)), (sign_at_index hs 95 (5,1,8) true (by decide +kernel)), (sign_at_index hs 39 (1,9,8) true (by decide +kernel)), (sign_at_index hs 41 (9,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 1 (by decide) (by decide) (by decide), eval_det_at .central 4 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 1 (by decide) (by decide) (by decide) true (sign_at_index hs 62 (0,2,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 79 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 85 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 107 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 8 (by decide) (by decide) (by decide) true (sign_at_index hs 1 (0,4,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 7 (0,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 4 6 (by decide) (by decide) (by decide) false (sign_at_index hs 20 (2,4,6) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 110 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 27 (2,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 99 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 55 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 114 (3,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 40 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 78 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 94 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 28 (4,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 9 (4,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 95 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 34 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 42 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 56 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 39 (1,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 7 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 35 (7,8,9) false (by decide +kernel))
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

theorem geometryN0210 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0210) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', hprod⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0210_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0210, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 3 1 6 7 (by decide) ⟨(sign_at_index hs 107 (0,3,6) true (by decide +kernel)), (sign_at_index hs 103 (3,1,6) true (by decide +kernel)), (sign_at_index hs 84 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 108 (0,3,7) true (by decide +kernel)), (sign_at_index hs 104 (3,1,7) true (by decide +kernel)), (sign_at_index hs 90 (1,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 3 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 3 9 6 (by decide) ⟨(sign_at_index hs 107 (0,3,6) true (by decide +kernel)), (sign_at_index hs 114 (3,9,6) true (by decide +kernel)), (sign_at_index hs 26 (9,0,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 7 (by decide) ⟨(sign_at_index hs 5 (0,4,7) true (by decide +kernel)), (sign_at_index hs 45 (4,1,7) true (by decide +kernel)), (sign_at_index hs 90 (1,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 6 4 8 (by decide) ⟨(sign_at_index hs 31 (0,6,8) true (by decide +kernel)), (sign_at_index hs 33 (6,4,8) true (by decide +kernel)), (sign_at_index hs 1 (4,0,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 4) (V 6)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 8 1 7 (by decide) ⟨(sign_at_index hs 7 (0,8,7) true (by decide +kernel)), (sign_at_index hs 115 (8,1,7) true (by decide +kernel)), (sign_at_index hs 90 (1,0,7) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 1 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 1) (V 8)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 9 6 (by decide) ⟨(sign_at_index hs 80 (2,3,6) true (by decide +kernel)), (sign_at_index hs 114 (3,9,6) true (by decide +kernel)), (sign_at_index hs 27 (9,2,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 8 9 (by decide) ⟨(sign_at_index hs 99 (3,4,9) true (by decide +kernel)), (sign_at_index hs 41 (4,8,9) true (by decide +kernel)), (sign_at_index hs 40 (8,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 8 (by decide) (by decide) (by decide)]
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
      have hf := connector_cost p 0 3 4 9 8 6 (by decide) (sign_at_index hs 63 (0,3,4) true (by decide +kernel))
        ⟨Or.inl ⟨(sign_at_index hs 52 (0,3,8) true (by decide +kernel)), (sign_at_index hs 93 (3,4,8) true (by decide +kernel)), (sign_at_index hs 1 (4,0,8) true (by decide +kernel))⟩, Or.inl ⟨(sign_at_index hs 107 (0,3,6) true (by decide +kernel)), (sign_at_index hs 112 (3,8,6) true (by decide +kernel)), (sign_at_index hs 31 (8,0,6) true (by decide +kernel))⟩, Or.inl ⟨(sign_at_index hs 99 (3,4,9) true (by decide +kernel)), (sign_at_index hs 41 (4,8,9) true (by decide +kernel)), (sign_at_index hs 40 (8,3,9) true (by decide +kernel))⟩, Or.inl ⟨(sign_at_index hs 1 (4,0,8) true (by decide +kernel)), (sign_at_index hs 31 (0,6,8) true (by decide +kernel)), (sign_at_index hs 33 (6,4,8) true (by decide +kernel))⟩, Or.inl ⟨(sign_at_index hs 99 (3,4,9) true (by decide +kernel)), (sign_at_index hs 28 (4,6,9) true (by decide +kernel)), (sign_at_index hs 114 (6,3,9) true (by decide +kernel))⟩, Or.inl ⟨(sign_at_index hs 1 (4,0,8) true (by decide +kernel)), (sign_at_index hs 38 (0,9,8) true (by decide +kernel)), (sign_at_index hs 41 (9,4,8) true (by decide +kernel))⟩, Or.inl ⟨(sign_at_index hs 107 (0,3,6) true (by decide +kernel)), (sign_at_index hs 114 (3,9,6) true (by decide +kernel)), (sign_at_index hs 26 (9,0,6) true (by decide +kernel))⟩⟩
      simp only [eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 6 8 (by decide) (by decide) (by decide), eval_det_at .central 3 9 6 (by decide) (by decide) (by decide), eval_det_at .central 4 8 9 (by decide) (by decide) (by decide)]
      norm_num [s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hprod
      norm_num [eval_coordinate, physical, Box.rho, Box.baseline, TwoLowerSide.Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 9 6 (by decide) ⟨(sign_at_index hs 79 (0,2,6) true (by decide +kernel)), (sign_at_index hs 80 (2,3,6) true (by decide +kernel)), (sign_at_index hs 114 (3,9,6) true (by decide +kernel)), (sign_at_index hs 26 (9,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 3 8 1 6 7 (by decide) ⟨(sign_at_index hs 52 (0,3,8) true (by decide +kernel)), (sign_at_index hs 105 (3,8,1) true (by decide +kernel)), (sign_at_index hs 96 (8,1,0) true (by decide +kernel)), (sign_at_index hs 65 (1,0,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 107 (0,3,6) true (by decide +kernel)), (sign_at_index hs 112 (3,8,6) true (by decide +kernel)), (sign_at_index hs 111 (8,1,6) true (by decide +kernel)), (sign_at_index hs 84 (1,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 108 (0,3,7) true (by decide +kernel)), (sign_at_index hs 116 (3,8,7) true (by decide +kernel)), (sign_at_index hs 115 (8,1,7) true (by decide +kernel)), (sign_at_index hs 90 (1,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 3 8 (by decide) (by decide) (by decide), eval_det_at .central 0 8 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 3 9 8 6 (by decide) ⟨(sign_at_index hs 107 (0,3,6) true (by decide +kernel)), (sign_at_index hs 114 (3,9,6) true (by decide +kernel)), (sign_at_index hs 36 (9,8,6) true (by decide +kernel)), (sign_at_index hs 31 (8,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 3 9 (by decide) (by decide) (by decide), eval_det_at .central 0 9 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 6 9 (by decide) ⟨(sign_at_index hs 99 (3,4,9) true (by decide +kernel)), (sign_at_index hs 100 (4,5,9) true (by decide +kernel)), (sign_at_index hs 29 (5,6,9) true (by decide +kernel)), (sign_at_index hs 114 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 8 9 (by decide) ⟨(sign_at_index hs 99 (3,4,9) true (by decide +kernel)), (sign_at_index hs 100 (4,5,9) true (by decide +kernel)), (sign_at_index hs 42 (5,8,9) true (by decide +kernel)), (sign_at_index hs 40 (8,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 8 6 9 (by decide) ⟨(sign_at_index hs 99 (3,4,9) true (by decide +kernel)), (sign_at_index hs 41 (4,8,9) true (by decide +kernel)), (sign_at_index hs 36 (8,6,9) true (by decide +kernel)), (sign_at_index hs 114 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 8 (by decide) (by decide) (by decide), eval_det_at .central 3 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 5 1 6 8 (by decide) ⟨(sign_at_index hs 30 (3,5,8) true (by decide +kernel)), (sign_at_index hs 95 (5,1,8) true (by decide +kernel)), (sign_at_index hs 111 (1,6,8) true (by decide +kernel)), (sign_at_index hs 112 (6,3,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 5 1 (by decide) (by decide) (by decide), eval_det_at .central 3 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 107 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 8 (by decide) (by decide) (by decide) true (sign_at_index hs 52 (0,3,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 9 (by decide) (by decide) (by decide) true (sign_at_index hs 51 (0,3,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 67 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 8 (by decide) (by decide) (by decide) false (sign_at_index hs 1 (0,4,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 5 (by decide) (by decide) (by decide) true (sign_at_index hs 70 (2,3,5) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 8 (by decide) (by decide) (by decide) true (sign_at_index hs 92 (2,3,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 27 (2,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 99 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 30 (3,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 114 (3,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 40 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 1 (by decide) (by decide) (by decide) true (sign_at_index hs 78 (4,5,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 100 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 28 (4,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 41 (4,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 95 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 34 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 29 (5,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 42 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 111 (1,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 39 (1,8,9) false (by decide +kernel))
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

theorem geometryN0213 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0213) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0213_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0213, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 3 4 6 9 (by decide) ⟨(sign_at_index hs 104 (0,3,6) true (by decide +kernel)), (sign_at_index hs 78 (3,4,6) true (by decide +kernel)), (sign_at_index hs 19 (4,0,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 48 (0,3,9) true (by decide +kernel)), (sign_at_index hs 96 (3,4,9) true (by decide +kernel)), (sign_at_index hs 15 (4,0,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 3 4 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 3 4 6 9 (by decide) ⟨(sign_at_index hs 77 (2,3,6) true (by decide +kernel)), (sign_at_index hs 78 (3,4,6) true (by decide +kernel)), (sign_at_index hs 17 (4,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 95 (2,3,9) true (by decide +kernel)), (sign_at_index hs 96 (3,4,9) true (by decide +kernel)), (sign_at_index hs 13 (4,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 4 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 6 (by decide) ⟨(sign_at_index hs 77 (2,3,6) true (by decide +kernel)), (sign_at_index hs 47 (3,5,6) true (by decide +kernel)), (sign_at_index hs 16 (5,2,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 6 9 (by decide) ⟨(sign_at_index hs 96 (3,4,9) true (by decide +kernel)), (sign_at_index hs 25 (4,6,9) true (by decide +kernel)), (sign_at_index hs 111 (6,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 8 9 (by decide) ⟨(sign_at_index hs 96 (3,4,9) true (by decide +kernel)), (sign_at_index hs 38 (4,8,9) true (by decide +kernel)), (sign_at_index hs 37 (8,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 7 8 (by decide) ⟨(sign_at_index hs 91 (4,5,8) true (by decide +kernel)), (sign_at_index hs 7 (5,7,8) true (by decide +kernel)), (sign_at_index hs 6 (7,4,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 5 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 50 (0,6,7) true (by decide +kernel)) (sign_at_index hs 53 (1,6,7) false (by decide +kernel))
      change _ ≤ (X 0).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 8 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 4 (0,8,7) true (by decide +kernel)) (sign_at_index hs 112 (1,8,7) false (by decide +kernel))
      change _ ≤ (X 2).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (sign_at_index hs 8 (0,9,7) true (by decide +kernel)) (sign_at_index hs 114 (1,9,7) false (by decide +kernel))
      change _ ≤ (X 3).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (sign_at_index hs 51 (2,6,7) true (by decide +kernel)) (sign_at_index hs 52 (3,6,7) false (by decide +kernel))
      change _ ≤ (X 1).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (sign_at_index hs 29 (2,6,8) true (by decide +kernel)) (sign_at_index hs 109 (3,6,8) false (by decide +kernel))
      change _ ≤ (X 2).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, Box.baseline,
        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (sign_at_index hs 24 (2,6,9) true (by decide +kernel)) (sign_at_index hs 111 (3,6,9) false (by decide +kernel))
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
        0 2 3 7 6 (by decide) ⟨(sign_at_index hs 76 (0,2,6) true (by decide +kernel)), (sign_at_index hs 77 (2,3,6) true (by decide +kernel)), (sign_at_index hs 52 (3,7,6) true (by decide +kernel)), (sign_at_index hs 50 (7,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 6 4 1 7 (by decide) ⟨(sign_at_index hs 50 (0,6,7) true (by decide +kernel)), (sign_at_index hs 54 (6,4,7) true (by decide +kernel)), (sign_at_index hs 42 (4,1,7) true (by decide +kernel)), (sign_at_index hs 87 (1,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 6 4 (by decide) (by decide) (by decide), eval_det_at .central 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 3 4 8 6 9 (by decide) ⟨(sign_at_index hs 66 (2,3,4) true (by decide +kernel)), (sign_at_index hs 90 (3,4,8) true (by decide +kernel)), (sign_at_index hs 0 (4,8,2) true (by decide +kernel)), (sign_at_index hs 89 (8,2,3) true (by decide +kernel))⟩
        ⟨(sign_at_index hs 77 (2,3,6) true (by decide +kernel)), (sign_at_index hs 78 (3,4,6) true (by decide +kernel)), (sign_at_index hs 30 (4,8,6) true (by decide +kernel)), (sign_at_index hs 29 (8,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 95 (2,3,9) true (by decide +kernel)), (sign_at_index hs 96 (3,4,9) true (by decide +kernel)), (sign_at_index hs 38 (4,8,9) true (by decide +kernel)), (sign_at_index hs 34 (8,2,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 3 4 (by decide) (by decide) (by decide), eval_det_at .central 2 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 8 9 (by decide) ⟨(sign_at_index hs 96 (3,4,9) true (by decide +kernel)), (sign_at_index hs 97 (4,5,9) true (by decide +kernel)), (sign_at_index hs 39 (5,8,9) true (by decide +kernel)), (sign_at_index hs 37 (8,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 7 8 (by decide) ⟨(sign_at_index hs 91 (4,5,8) true (by decide +kernel)), (sign_at_index hs 92 (5,1,8) true (by decide +kernel)), (sign_at_index hs 112 (1,7,8) true (by decide +kernel)), (sign_at_index hs 6 (7,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 1 (by decide) (by decide) (by decide), eval_det_at .central 4 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 9 8 (by decide) ⟨(sign_at_index hs 91 (4,5,8) true (by decide +kernel)), (sign_at_index hs 92 (5,1,8) true (by decide +kernel)), (sign_at_index hs 36 (1,9,8) true (by decide +kernel)), (sign_at_index hs 38 (9,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 1 (by decide) (by decide) (by decide), eval_det_at .central 4 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 76 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 82 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 104 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 64 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 9 (by decide) (by decide) (by decide) false (sign_at_index hs 15 (0,4,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 23 (0,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 4 (0,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 107 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 24 (2,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 96 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 52 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 111 (3,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 37 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 91 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 25 (4,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 6 (4,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 9 (by decide) (by decide) (by decide) true (sign_at_index hs 10 (4,7,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 92 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 6 8 (by decide) (by decide) (by decide) false (sign_at_index hs 31 (5,6,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 7 (5,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 8 9 (by decide) (by decide) (by decide) true (sign_at_index hs 39 (5,8,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 53 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 36 (1,8,9) false (by decide +kernel))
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

theorem geometryN0215 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsN0215) : False := by
  have p := q.lower
  have hbox := q.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := q.diagonal_sums .central (by norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]; exact hfloor)
  apply N0215_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsN0215, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 4 1 7 8 (by decide) ⟨(sign_at_index hs 8 (0,4,7) true (by decide +kernel)), (sign_at_index hs 47 (4,1,7) true (by decide +kernel)), (sign_at_index hs 92 (1,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 4 (0,4,8) true (by decide +kernel)), (sign_at_index hs 0 (4,1,8) true (by decide +kernel)), (sign_at_index hs 98 (1,0,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 5 1 7 8 (by decide) ⟨(sign_at_index hs 7 (0,5,7) true (by decide +kernel)), (sign_at_index hs 91 (5,1,7) true (by decide +kernel)), (sign_at_index hs 92 (1,0,7) true (by decide +kernel))⟩ ⟨(sign_at_index hs 3 (0,5,8) true (by decide +kernel)), (sign_at_index hs 97 (5,1,8) true (by decide +kernel)), (sign_at_index hs 98 (1,0,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 3 4 6 9 (by decide) ⟨(sign_at_index hs 82 (2,3,6) true (by decide +kernel)), (sign_at_index hs 83 (3,4,6) true (by decide +kernel)), (sign_at_index hs 22 (4,2,6) true (by decide +kernel))⟩ ⟨(sign_at_index hs 100 (2,3,9) true (by decide +kernel)), (sign_at_index hs 101 (3,4,9) true (by decide +kernel)), (sign_at_index hs 18 (4,2,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 4 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 6 (by decide) ⟨(sign_at_index hs 82 (2,3,6) true (by decide +kernel)), (sign_at_index hs 52 (3,5,6) true (by decide +kernel)), (sign_at_index hs 21 (5,2,6) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 6 9 (by decide) ⟨(sign_at_index hs 101 (3,4,9) true (by decide +kernel)), (sign_at_index hs 30 (4,6,9) true (by decide +kernel)), (sign_at_index hs 116 (6,3,9) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 1 7 8 (by decide) ⟨(sign_at_index hs 97 (5,1,8) true (by decide +kernel)), (sign_at_index hs 117 (1,7,8) true (by decide +kernel)), (sign_at_index hs 12 (7,5,8) true (by decide +kernel))⟩
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide)]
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
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 9 6 (by decide) ⟨(sign_at_index hs 81 (0,2,6) true (by decide +kernel)), (sign_at_index hs 82 (2,3,6) true (by decide +kernel)), (sign_at_index hs 116 (3,9,6) true (by decide +kernel)), (sign_at_index hs 28 (9,0,6) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 8 1 7 (by decide) ⟨(sign_at_index hs 87 (0,2,7) true (by decide +kernel)), (sign_at_index hs 10 (2,8,7) true (by decide +kernel)), (sign_at_index hs 117 (8,1,7) true (by decide +kernel)), (sign_at_index hs 92 (1,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 8 (by decide) (by decide) (by decide), eval_det_at .central 0 8 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 9 8 1 7 (by decide) ⟨(sign_at_index hs 13 (0,9,7) true (by decide +kernel)), (sign_at_index hs 37 (9,8,7) true (by decide +kernel)), (sign_at_index hs 117 (8,1,7) true (by decide +kernel)), (sign_at_index hs 92 (1,0,7) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 9 8 (by decide) (by decide) (by decide), eval_det_at .central 0 8 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 6 9 (by decide) ⟨(sign_at_index hs 101 (3,4,9) true (by decide +kernel)), (sign_at_index hs 102 (4,5,9) true (by decide +kernel)), (sign_at_index hs 31 (5,6,9) true (by decide +kernel)), (sign_at_index hs 116 (6,3,9) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 7 8 (by decide) ⟨(sign_at_index hs 96 (4,5,8) true (by decide +kernel)), (sign_at_index hs 97 (5,1,8) true (by decide +kernel)), (sign_at_index hs 117 (1,7,8) true (by decide +kernel)), (sign_at_index hs 11 (7,4,8) true (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 1 (by decide) (by decide) (by decide), eval_det_at .central 4 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [3, 1, -2, 9, 10, -1, -4, -4, -4, -2, -5, -9, -8, -5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [0, 0, 0, 2, 2, 0, 5, 1, -3, 3, -10, 0, -3, -6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [7, 4, 2, -5, -3, 0, -8, 2, 0, -6, 7, 1, 5, 10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [1, -1, -2, 0, 1, 0, -6, 2, -1, 9, -10, -1, -1, 8] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [0, 0, 1, -2, 1, 0, 10, -7, 5, -6, 6, -4, 2, -8] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [5, 4, 3, -3, -3, 1, -8, -2, -1, -5, 6, 1, 4, 10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [0, 1, 0, 0, 0, 0, 2, 0, 1, -8, 8, 1, 1, -10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [1, 1, 1, 0, 0, 0, 3, 0, 1, -10, 10, 0, 1, -8] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [5, 8, 4, -4, -7, 1, -9, -4, 2, -7, 10, 4, 5, 6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [4, 6, 4, -1, -2, 1, -4, -5, -2, -9, 10, 0, 0, 10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 3 (by decide) (by decide) (by decide) true (sign_at_index hs 61 (0,2,3) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 6 (by decide) (by decide) (by decide) true (sign_at_index hs 81 (0,2,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 2 7 (by decide) (by decide) (by decide) true (sign_at_index hs 87 (0,2,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 109 (0,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 4 1 (by decide) (by decide) (by decide) true (sign_at_index hs 69 (0,4,1) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 3 (0,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 0 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 9 (0,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 3 6 (by decide) (by decide) (by decide) true (sign_at_index hs 82 (2,3,6) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 4 9 (by decide) (by decide) (by decide) false (sign_at_index hs 18 (2,4,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 5 7 (by decide) (by decide) (by decide) true (sign_at_index hs 5 (2,5,7) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 1 7 (by decide) (by decide) (by decide) false (sign_at_index hs 112 (2,1,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 2 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 29 (2,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 4 9 (by decide) (by decide) (by decide) true (sign_at_index hs 101 (3,4,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 57 (3,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 6 9 (by decide) (by decide) (by decide) false (sign_at_index hs 116 (3,6,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 3 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 42 (3,8,9) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 8 (by decide) (by decide) (by decide) true (sign_at_index hs 96 (4,5,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 5 9 (by decide) (by decide) (by decide) true (sign_at_index hs 102 (4,5,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 0 (4,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 6 9 (by decide) (by decide) (by decide) true (sign_at_index hs 30 (4,6,9) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 4 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 11 (4,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 1 8 (by decide) (by decide) (by decide) true (sign_at_index hs 97 (5,1,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 5 7 8 (by decide) (by decide) (by decide) false (sign_at_index hs 12 (5,7,8) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 7 (by decide) (by decide) (by decide) false (sign_at_index hs 58 (1,6,7) false (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 6 8 (by decide) (by decide) (by decide) true (sign_at_index hs 113 (1,6,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 7 8 (by decide) (by decide) (by decide) true (sign_at_index hs 117 (1,7,8) true (by decide +kernel))
  refine ⟨?_, ?_⟩
  · exact triangleFactor_nonneg p .central 1 8 9 (by decide) (by decide) (by decide) false (sign_at_index hs 41 (1,8,9) false (by decide +kernel))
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
