module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Costs
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.TraceData
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Tables05

/-! Geometric verification of the two-lower upper/top-cap leaf factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cert.Expr Cover SignTrace TwoLowerSide

open TwoLowerCaps (top_costs)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

section

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem geometryX0089 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsX0089) : False := by
  have p := q.lower
  have hbox := p.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := p.diagonal_sums .central (by norm_num [Box.rho]; exact hfloor)
  apply X0089_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsX0089, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 7 (by decide) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 9 5 7 (by decide) (triangleTests_sound (a := 0) (b := 9) (c := 5) (x := 7) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 5 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 0) (V 5) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 6 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 5) (x := 6) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 5 6 8 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 6) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (1,6,7)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 0).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 8 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (show OrientHolds true (Bracket.eval W (0,8,7)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (1,8,7)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 2).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (show OrientHolds true (Bracket.eval W (0,9,7)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (1,9,7)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 3).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (show OrientHolds true (Bracket.eval W (2,6,7)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,7)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 1).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 2).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 3).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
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
        0 3 4 7 6 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,3,4)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,4,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (4,7,0)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,0,3)) from Bracket.read_sound hs (by decide +kernel))⟩
        ⟨(show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,4,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (4,7,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,0,6)) from Bracket.read_sound hs (by decide +kernel))⟩ ⟨(show OrientHolds true (Bracket.eval W (0,3,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,4,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,0,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 3 4 (by decide) (by decide) (by decide), eval_det_at .central 0 4 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 3 8 1 6 7 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,3,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,8,1)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,1,0)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel))⟩
        ⟨(show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,8,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,1,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,6)) from Bracket.read_sound hs (by decide +kernel))⟩ ⟨(show OrientHolds true (Bracket.eval W (0,3,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,8,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,1,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,7)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 3 8 (by decide) (by decide) (by decide), eval_det_at .central 0 8 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 6 4 7 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,4,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,0,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 6 4 (by decide) (by decide) (by decide), eval_det_at .central 0 4 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 9 5 6 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (4,9,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,5,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,4,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 9 5 (by decide) (by decide) (by decide), eval_det_at .central 4 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 9 7 6 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (4,9,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,7,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,4,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 9 7 (by decide) (by decide) (by decide), eval_det_at .central 4 7 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [3, 2, 0, 0, 1, 1, -10, 5, -2, -9, 0, 0, 0, 8] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-3, 0, 0, 0, 0, 0, 9, -2, 0, 1, 10, -9, -4, -5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [6, 3, 1, 3, 1, 2, -10, 4, -3, -10, 3, 0, -1, 4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (8) [-4, -8, 3, -1, -10, 0, 2, 3, -6, -4, 4, 2, -1, -9] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [3, -3, 1, 3, -3, -2, -10, -1, 2, 0, 5, -2, -8, 4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [5, 1, 1, 2, 0, 2, -10, 4, -2, -8, 2, 0, 0, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [2, 3, -1, 4, 3, 1, -10, 2, -2, -2, 2, 2, 2, -2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [2, 1, 0, 8, 0, 1, -10, 1, -4, -2, 2, -5, 1, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [-5, -7, -3, 0, -4, -2, 2, -10, 6, 6, 8, 1, -5, -7] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [1, 4, 2, -7, 3, 4, 5, 4, -5, 8, 2, 6, -6, -10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-2, -2, -1, 4, -2, -2, -10, -4, 3, -7, -2, -2, 5, 7] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [3, -1, 3, -3, -1, 0, -10, 0, -2, -5, 3, 1, 2, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (6) [3, -1, 2, 0, -2, 2, -10, 4, -6, -6, -1, 5, 3, -3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-1, -4, -1, -7, -2, 3, 10, 5, 4, 7, -9, 6, 4, -7] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [3, 0, 2, -2, -1, 1, -10, 3, -1, -6, 4, 0, 0, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (6) [2, -1, 2, -3, -2, 0, -10, 2, -2, -6, 2, 1, 2, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [2, 1, 2, -3, 1, -1, -10, 1, 0, -1, 7, -1, -1, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [-5, -7, 1, -4, -10, -1, 5, -3, 2, -6, -3, 2, 1, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [-3, -2, -4, -5, 1, -6, 4, -10, 4, 9, -7, 0, 1, -2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (6) [-10, -2, 0, -2, -1, 1, 6, -5, 4, -7, 1, 1, -7, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [10, 4, 2, 6, -2, -8, -3, 9, 10, -5, -10, 3, 9, -9] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (7) [2, -3, 3, -6, -2, 0, -10, 2, -1, -4, 3, -3, 2, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [-2, -1, 4, 1, -3, 5, -4, 6, 0, -10, 8, -2, -1, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [1, 0, -1, -10, 1, -2, 5, -1, -1, 8, 2, -1, -1, -10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [4, -10, -4, 4, -8, -1, 6, -3, -1, -5, -1, 4, -1, -4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [-1, -3, 0, -2, -4, 0, -10, 3, -1, 3, 3, 5, -2, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (10) [2, -5, 1, -7, -2, -3, 6, -3, -10, -2, -8, 9, -6, -2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [3, 2, 0, -10, 7, 2, 7, -4, 2, -5, 4, -3, 0, -8] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [-5, -8, 0, -6, -8, 2, -1, -3, -2, -1, 10, 2, 1, -6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [2, -2, 0, -10, -2, 2, 6, 0, -2, -4, 6, 4, 6, -5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-2, 5, 0, 3, 1, 2, -10, 2, 5, -1, -4, 2, 3, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [9, -7, 0, -9, -7, -9, -1, -2, 3, 10, 8, -5, -8, 6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [1, -2, 1, -4, -4, 4, -10, 5, 6, 4, -4, 4, 3, -3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-3, -2, 0, -1, -6, 4, 1, -3, 8, -10, -3, 5, 10, -6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [-3, -2, 1, -10, -3, -2, 5, -4, 3, -5, 6, -3, 4, -4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [-2, -1, 0, -9, 0, -3, 7, -2, -7, 2, -5, 10, -4, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [5, 1, 0, -3, 1, -9, -3, 7, -9, 10, -3, 10, -8, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [3, 1, 0, 2, -7, -1, -10, 2, 7, 1, -4, 6, 4, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [8, 2, 0, -1, 1, -2, -6, 3, 4, -10, 0, 6, -1, 3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [8, -3, 0, 8, -3, 4, -9, -5, -4, -10, 6, 7, 0, -5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (7) [2, 0, 1, -2, -1, 2, -10, 5, -1, -3, -1, 7, -3, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (8) [5, -6, 1, -2, -10, -3, -3, 7, 0, 0, -3, 4, -2, -3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (10) [9, 2, 1, -1, -2, 0, -10, 4, -4, -6, 1, 7, -6, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [1, -1, 1, -2, -1, 2, -10, 2, -6, 0, 7, 2, -6, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [1, -3, 0, -10, -6, -4, -4, -1, 2, 8, 4, 1, 7, -7] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [10, 4, 0, -1, 4, -2, -4, 1, 6, -9, 2, 3, -6, 6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (10) [0, -1, 1, 3, 8, 10, 4, 8, -7, -10, -3, 2, -6, -7] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (6) [6, -2, 1, -7, -2, -3, -10, 7, -9, 10, -8, 7, 6, -6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-1, 8, 0, -8, 6, 0, 7, 0, 7, 6, 5, -3, 0, -10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [5, 5, 0, 3, 9, 2, -10, -1, 0, -9, -3, -2, 4, 4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [5, 1, 0, 3, 4, 4, -10, 4, 0, -4, -3, -3, 3, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (7) [-6, -3, 1, -10, -5, 4, -2, -6, 5, -5, 4, 4, 4, -5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [0, 2, 0, -8, 1, -2, 0, -2, 3, -1, 8, -10, 8, -4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [10, 0, 0, 7, 2, 0, -9, 8, 1, -7, -6, 4, 4, -2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [8, -3, 0, -5, -3, -4, -3, -9, 3, 10, 8, 3, -9, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [3, 0, 0, -5, 1, -2, -1, 2, 1, 1, 0, 10, -5, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [9, 3, 0, 10, 2, 5, -9, 5, -5, -5, -4, -3, 2, -4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [-1, -1, 1, -3, -4, 1, -10, -2, 8, 10, -3, 9, -7, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [10, 2, 0, -7, 2, -3, -8, 8, -7, 0, -3, 9, 3, -2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [3, 0, 0, 8, 4, -3, -9, 5, -1, 0, -8, 10, -10, 7] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [1, 2, 0, 2, 3, 9, -10, 9, -4, -5, 9, -5, 0, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [6, 4, 0, 3, 7, 2, -10, 3, -5, -5, -2, -3, 1, 3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [4, -2, 0, 2, -3, -1, -1, -1, -1, -3, -10, 4, 6, -2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [3, 7, 0, -4, 4, -4, 10, 0, -2, 2, 0, -6, 1, -6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [3, 2, 0, 2, 6, 3, -10, 0, -1, -2, -2, -5, 5, 4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [4, -2, 0, -2, -4, 2, -1, -3, 4, -9, 10, -10, 8, -5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [0, 0, 0, 1, 3, 5, -10, 4, 6, -3, -4, 1, 4, 4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (7) [1, -4, 1, -6, -9, -1, -10, 2, -5, -4, -7, 2, 5, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-3, 8, 1, 1, 10, 3, 5, -1, 6, -7, 1, 2, -9, 4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [-10, 2, 0, -1, 7, 3, 1, -5, -3, 0, -2, 7, -7, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [4, 2, 0, -3, 0, -4, -3, -3, -10, 5, 6, -4, -4, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [-6, -10, 0, -3, -7, 9, 2, -2, 9, -5, -7, 6, 4, -5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [-10, 9, 0, -5, 6, 2, 9, -4, -4, 1, -4, -4, -6, 4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (9) [-1, 4, 0, -6, 3, 0, -7, -3, -2, -8, 4, 3, -10, 6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [0, 3, -1, 5, 3, 0, -5, -3, -1, -10, 8, -5, -6, 7] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (7) [-2, 1, -1, -2, 1, -1, -2, -4, -3, -7, 6, 0, -10, 4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [3, 0, 0, -1, 0, 0, -10, 3, -4, -6, 3, -2, 5, 4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-3, -1, 1, -4, -1, -1, 10, -4, -1, 6, 1, 1, -7, -2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [-1, -6, 0, -7, -10, 1, -5, -1, 1, 3, 3, -4, 7, -5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [2, 1, 0, 2, 1, 0, -10, 2, -1, -5, -2, 1, 7, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [-4, -4, 0, -1, -5, 0, -3, 2, -6, -3, -3, 10, 2, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [-1, -1, 0, -8, -3, 0, -6, 1, -5, -1, -2, 6, 10, -3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [-2, -2, 1, -2, -3, -1, 10, -2, 2, 4, -1, 2, -6, -3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [2, 1, 0, 1, 0, 1, -10, 2, -1, -6, -1, 0, 8, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (7) [-2, 0, 0, -4, -1, 0, 1, -1, -2, -10, -7, 10, 0, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [0, 7, -2, -4, 9, 4, 6, -5, 4, -9, 3, -10, 0, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [-7, -5, 0, -8, -8, -1, 3, 0, -10, -8, 4, 3, 5, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-1, 0, 1, 0, 0, 0, 9, 0, 3, 6, -2, 3, -10, -2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [5, 7, 0, 1, 10, 0, -5, 0, -5, 2, -4, 2, -4, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 2 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 2 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 3 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 4 1 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,4,1)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 5 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,5,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 5 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 6 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 3 5 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,3,5)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 2 4 6 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (2,4,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 4 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 2 1 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (2,1,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 6 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 4 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 3 1 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (3,1,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 1 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 3 6 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (3,6,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 4 5 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (4,5,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 5 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 4 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 6 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 4 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 4 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (4,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 1 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,1,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 1 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,1,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 6 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 1 6 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (1,6,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 1 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 6 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (6,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 6 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 7 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (7,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 7 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hfloor
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := (top_costs p 3 q.topS).1
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := (top_costs p 3 q.topS).2.1
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryX0091 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsX0091) : False := by
  have p := q.lower
  have hbox := p.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := p.diagonal_sums .central (by norm_num [Box.rho]; exact hfloor)
  apply X0091_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsX0091, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 4 1 6 7 (by decide) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 6 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 5) (x := 6) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 4 7 6 (by decide) (triangleTests_sound (a := 2) (b := 4) (c := 7) (x := 6) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 4 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 6 1 7 (by decide) (triangleTests_sound (a := 2) (b := 6) (c := 1) (x := 7) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 6)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 9 7 8 (by decide) (triangleTests_sound (a := 4) (b := 9) (c := 7) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 7 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 4) (V 7) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 6 9 8 (by decide) (triangleTests_sound (a := 5) (b := 6) (c := 9) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        6 9 7 8 (by decide) (triangleTests_sound (a := 6) (b := 9) (c := 7) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 6 7 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 6) (V 7) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (1,6,7)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 0).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 8 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (show OrientHolds true (Bracket.eval W (0,8,7)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (1,8,7)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 2).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (show OrientHolds true (Bracket.eval W (0,9,7)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (1,9,7)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 3).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (show OrientHolds true (Bracket.eval W (2,6,7)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,7)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 1).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 2).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 3).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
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
        0 2 6 1 7 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,2,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (2,6,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,1,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,7)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 6 (by decide) (by decide) (by decide), eval_det_at .central 0 6 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 6 9 7 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,9,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,7,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,0,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 6 9 (by decide) (by decide) (by decide), eval_det_at .central 0 9 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 6 9 7 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,9,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,7,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,2,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 6 9 (by decide) (by decide) (by decide), eval_det_at .central 2 9 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        3 4 5 6 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (3,4,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (4,5,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,3,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 3 4 5 (by decide) (by decide) (by decide), eval_det_at .central 3 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 7 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (4,5,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,1,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,4,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 1 (by decide) (by decide) (by decide), eval_det_at .central 4 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 9 7 6 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (4,9,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,7,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,4,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 9 7 (by decide) (by decide) (by decide), eval_det_at .central 4 7 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := q.upper_area_bound
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 2 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 2 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 4 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,4,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 3 5 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,3,5)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 2 1 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (2,1,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 6 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 6 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 6 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 4 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,4,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 4 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,4,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 4 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 3 6 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (3,6,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 4 5 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (4,5,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 5 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 4 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 1 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,1,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 1 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,1,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 1 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,1,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 6 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 1 6 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (1,6,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 1 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 6 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (6,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 6 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 6 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (6,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 6 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 7 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (7,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 7 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := (top_costs p 3 q.topS).1
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := (top_costs p 3 q.topS).2.1
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryX0093 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsX0093) : False := by
  have p := q.lower
  have hbox := p.central_box hP hQ
  obtain ⟨hfloor', hprod⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := p.diagonal_sums .central (by norm_num [Box.rho]; exact hfloor)
  apply X0093_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsX0093, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 2 4 6 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 4) (x := 6) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 2 4 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 3 1 6 7 (by decide) (triangleTests_sound (a := 0) (b := 3) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 1) (x := 7) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 3 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 7 (by decide) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 6 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 5) (x := 6) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 4 5 6 8 (by decide) (triangleTests_sound (a := 2) (b := 4) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 5) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 4 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 4 9 6 (by decide) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 4 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 6 1 7 (by decide) (triangleTests_sound (a := 2) (b := 6) (c := 1) (x := 7) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 1) (V 6)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 9 7 8 (by decide) (triangleTests_sound (a := 4) (b := 9) (c := 7) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 7 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 4) (V 7) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 6 9 8 (by decide) (triangleTests_sound (a := 5) (b := 6) (c := 9) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        6 9 7 8 (by decide) (triangleTests_sound (a := 6) (b := 9) (c := 7) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 6 7 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 6) (V 7) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (1,6,7)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 0).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 8 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (show OrientHolds true (Bracket.eval W (0,8,7)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (1,8,7)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 2).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (show OrientHolds true (Bracket.eval W (0,9,7)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (1,9,7)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 3).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (show OrientHolds true (Bracket.eval W (2,6,7)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,7)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 1).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 2).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 3).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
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
      have hf := hprod
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 4 8 6 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,2,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (2,4,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (4,8,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,0,6)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 4 (by decide) (by decide) (by decide), eval_det_at .central 0 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 6 1 7 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,2,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (2,6,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,1,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,7)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 6 (by decide) (by decide) (by decide), eval_det_at .central 0 6 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 3 9 7 6 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,3,9)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,9,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,7,0)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,0,3)) from Bracket.read_sound hs (by decide +kernel))⟩
        ⟨(show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,9,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,7,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,0,6)) from Bracket.read_sound hs (by decide +kernel))⟩ ⟨(show OrientHolds true (Bracket.eval W (0,3,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,9,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,7,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,0,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 3 9 (by decide) (by decide) (by decide), eval_det_at .central 0 9 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 4 9 5 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,4,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (4,9,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,5,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,0,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 4 9 (by decide) (by decide) (by decide), eval_det_at .central 0 9 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 6 9 7 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,9,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,7,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,0,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 6 9 (by decide) (by decide) (by decide), eval_det_at .central 0 9 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 6 9 1 7 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,9,1)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,1,2)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,2,6)) from Bracket.read_sound hs (by decide +kernel))⟩
        ⟨(show OrientHolds true (Bracket.eval W (2,6,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,9,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,1,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,2,7)) from Bracket.read_sound hs (by decide +kernel))⟩ ⟨(show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,9,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,1,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,2,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 6 9 (by decide) (by decide) (by decide), eval_det_at .central 2 9 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 6 9 7 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,9,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,7,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,2,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 6 9 (by decide) (by decide) (by decide), eval_det_at .central 2 9 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 5 1 7 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (4,5,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,1,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,4,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 5 1 (by decide) (by decide) (by decide), eval_det_at .central 4 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 9 5 6 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (4,9,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,5,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,4,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 9 5 (by decide) (by decide) (by decide), eval_det_at .central 4 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 1 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,1)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 2 1 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 2 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 3 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 4 6 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,4,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 7 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 3 5 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,3,5)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 4 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,4,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 4 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 2 1 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (2,1,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 6 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 6 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 6 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 4 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 1 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,1,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 1 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 3 6 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (3,6,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 4 5 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (4,5,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 5 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 4 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 6 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 4 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 4 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (4,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 1 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,1,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 1 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,1,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 6 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 1 6 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (1,6,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 1 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 1 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 1 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 1 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (1,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 1 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 6 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (6,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 6 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 7 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (7,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 7 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := (top_costs p 3 q.topS).2.2.1
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := (top_costs p 3 q.topS).1
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := (top_costs p 3 q.topS).2.1
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryX0097 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsX0097) : False := by
  have p := q.lower
  have hbox := p.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := p.diagonal_sums .central (by norm_num [Box.rho]; exact hfloor)
  apply X0097_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsX0097, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 4 1 7 8 (by decide) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 6 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 5) (x := 6) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 3 1 6 7 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 3) (c := 1) (x := 7) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 3 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 1 7 8 (by decide) (triangleTests_sound (a := 4) (b := 1) (c := 7) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 1 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 9 7 8 (by decide) (triangleTests_sound (a := 4) (b := 9) (c := 7) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 7 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 4) (V 7) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 6 9 8 (by decide) (triangleTests_sound (a := 5) (b := 6) (c := 9) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (1,6,7)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 0).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 8 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (show OrientHolds true (Bracket.eval W (0,8,7)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (1,8,7)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 2).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (show OrientHolds true (Bracket.eval W (0,9,7)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (1,9,7)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 3).1-(X 1).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (show OrientHolds true (Bracket.eval W (2,6,7)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,7)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 1).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 2).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (show OrientHolds true (Bracket.eval W (2,6,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,6,9)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 3).2-(X 0).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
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
        0 2 3 7 6 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,2,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (2,3,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,7,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,0,6)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 4 8 6 (by decide) ⟨(show OrientHolds true (Bracket.eval W (2,3,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,4,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (4,8,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,2,6)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 3 4 (by decide) (by decide) (by decide), eval_det_at .central 2 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        4 9 5 7 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (4,9,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,5,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,4,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 9 5 (by decide) (by decide) (by decide), eval_det_at .central 4 5 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.spread_second 0 6 9 1 7 8 (by decide)
        ⟨(show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,9,1)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,1,0)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,6)) from Bracket.read_sound hs (by decide +kernel))⟩
        ⟨(show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,9,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,1,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,7)) from Bracket.read_sound hs (by decide +kernel))⟩ ⟨(show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,9,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,1,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,8)) from Bracket.read_sound hs (by decide +kernel))⟩
        (mul_neg_of_pos_of_neg (show OrientHolds true (Bracket.eval W (6,1,7)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (6,1,8)) from Bracket.read_sound hs (by decide +kernel))) (mul_neg_of_pos_of_neg (show OrientHolds true (Bracket.eval W (0,9,7)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (0,9,8)) from Bracket.read_sound hs (by decide +kernel)))
      have hg := neg_abs_le (sarea (V 6) (V 7) (V 8) - sarea (V 1) (V 7) (V 8))
      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k, ite_true]
      rw [eval_det_at .central 0 6 9 (by decide) (by decide) (by decide), eval_det_at .central 0 9 1 (by decide) (by decide) (by decide), eval_det_at .central 6 7 8 (by decide) (by decide) (by decide), eval_det_at .central 1 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf,hg]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 3 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 2 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 2 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 3 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,3,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 5 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,5,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 5 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 2 4 6 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (2,4,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 4 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 2 1 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (2,1,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 1 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 6 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 4 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,4,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 4 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,4,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 4 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 1 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,1,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 1 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 3 6 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (3,6,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 3 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 6 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 4 5 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (4,5,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 5 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 4 5 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (4,5,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 5 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 4 1 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (4,1,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 1 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 4 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 4 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (4,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 1 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,1,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 1 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,1,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 6 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 1 6 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (1,6,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 1 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 1 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 1 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 6 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (6,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 6 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 7 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (7,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 7 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := (top_costs p 3 q.topS).2.2.1
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := (top_costs p 3 q.topS).1
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := (top_costs p 3 q.topS).2.1
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

end

end Heilbronn.Ten.SixBoundary.TwoLowerTop
