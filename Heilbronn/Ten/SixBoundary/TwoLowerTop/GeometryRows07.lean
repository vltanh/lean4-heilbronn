module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Costs
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.TraceData
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Tables07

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

theorem geometryX0112 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsX0112) : False := by
  have p := q.lower
  have hbox := p.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := p.diagonal_sums .central (by norm_num [Box.rho]; exact hfloor)
  apply X0112_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsX0112, List.forall_mem_cons]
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
        5 1 7 6 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (5,1,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,5,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide), eval_det_at .central 5 7 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [1, 0, -1, 6, -10, -2, -4, -1, 1, 3, 1, 0, 0, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (9) [7, -1, 4, -8, 3, 0, -10, 6, -3, -6, 8, 0, -5, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [1, 1, -1, 10, -3, 0, -5, -1, 2, -8, 3, -3, -6, 3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [0, 1, -1, 1, 0, -1, -8, 0, -1, -9, -6, 5, 1, 10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [1, 2, 0, -4, -10, -1, -4, 1, 3, 0, 0, 1, 4, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [-1, -1, 2, 5, -6, 3, -2, -1, 1, -3, 10, -5, -3, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [2, 2, 1, -10, 1, -1, 1, 2, 0, 7, 10, -5, 0, -7] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [2, 1, 1, -10, -6, 0, 1, 4, 1, -3, -2, 2, 1, 4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [0, 1, 2, -5, 3, 3, -5, 2, 0, 0, -8, 10, 2, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (7) [-1, -5, 4, -6, 4, -1, -10, 2, 0, -2, 3, 10, -9, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (8) [1, 2, -1, 1, -1, -2, -6, 2, -1, -7, 10, -1, 1, -8] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-4, -4, 2, 10, 2, 3, -5, -5, -1, -4, 2, -1, 0, -2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (8) [-9, 2, 1, 7, -10, 3, -5, -7, 7, -7, -4, 8, 6, -7] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (6) [1, 1, 2, -6, -2, 2, -3, 3, 0, -10, 4, -1, 3, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (7) [8, -2, 3, -8, 4, 1, -6, 8, -1, -10, 3, 3, -5, 5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [-1, -3, 4, 8, -3, 6, -2, 0, 3, -10, -7, 7, 1, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (8) [8, -2, 4, -7, 3, -1, -10, 5, -1, -4, 10, 2, -4, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [2, 3, 1, -6, 4, -1, -10, 5, -3, -5, 8, 1, 1, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [3, -1, 3, -8, 10, 0, -9, 6, -4, -4, 6, -2, -1, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (6) [0, -2, 0, 0, -5, 1, -5, -2, 3, -6, -9, 10, -1, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [-2, -2, 0, -10, -4, 0, 5, -2, -1, 7, 6, -3, -5, -4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [0, -1, 0, 5, -10, 1, 2, 0, -1, 9, -4, 8, -5, -4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [-2, -2, 2, -7, -3, 1, 10, 0, 0, 7, -9, 9, -2, -6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [-1, 0, 0, -10, -1, 1, 6, 0, -1, 4, -1, 5, -2, -7] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [-3, 0, 2, 0, -10, 0, 7, -2, -1, 7, -1, 0, -4, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [-2, -1, 2, 2, -9, 2, 7, 0, 0, 10, 6, -5, -7, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [-5, -4, 2, -4, -2, 1, 10, -3, -5, 7, 4, -1, -7, -4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [2, 2, 1, -6, 8, -2, -5, 2, 2, -5, 5, -7, -4, 10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-3, -3, -1, -5, 0, 2, 3, -2, 0, 10, -1, 2, -2, -4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-4, -4, 2, -5, 3, 1, 8, -4, -4, 9, 5, -3, -10, -2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [-3, -3, 3, 2, -9, 0, 10, -1, -3, 1, 4, -5, -3, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [-3, -4, 3, 2, -10, 0, 10, -1, -3, 2, 3, -3, -4, -2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [5, 6, 0, 0, 5, -2, -10, 3, 1, -9, 3, -4, 2, 8] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [3, 2, 0, 8, -7, 0, -2, 2, 0, -7, -4, 4, 10, -6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [0, 0, 2, -5, 4, -1, -7, 2, -1, 2, 10, -7, -4, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [2, 2, -1, 8, -7, 1, -4, 1, 2, -4, -7, 6, 10, -5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [0, 1, -1, 0, -4, 1, 2, -2, 0, -8, -5, 10, -1, -2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [1, 3, -1, -4, 5, 0, 5, -3, 2, -10, -3, 5, -9, 7] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [5, 5, -2, 3, -2, -1, -10, 5, 5, -9, -1, 0, 9, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (7) [-1, 0, 1, -8, 2, -3, -9, 2, -3, 8, 10, -4, -3, -6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [4, 5, 0, -1, 4, -1, -9, 4, 5, -9, 0, -2, 1, 10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [1, 4, -1, -6, -9, 2, -3, 1, 3, 3, -6, 10, -3, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [-1, 1, -2, -8, 7, -2, -10, 0, 0, 2, 4, -4, -5, 8] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [2, 4, 2, -9, 9, 1, -2, 0, 3, -9, 5, -2, -10, 10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [4, -1, 5, -9, -8, 0, 1, 3, 0, -1, 10, -6, 3, -2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [1, 0, -2, 4, -5, -2, 0, 0, 0, -10, -3, 3, 5, -3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [-1, 4, -1, -10, 4, 0, -8, -2, 1, -5, -4, 8, -2, 7] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [0, -1, -2, -1, 4, -3, -6, 2, -1, 4, 7, -10, -6, 5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [1, -2, -2, 7, -7, -2, 0, 0, -1, -8, -6, 6, 10, -10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [1, 1, 1, -8, 8, 0, -4, -1, 1, 2, 5, -3, -10, 8] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [0, 3, 0, -5, 3, -1, 3, -1, 2, -9, 2, -4, -7, 10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [3, 1, 0, 7, -7, 2, -6, 2, 1, -1, -3, 2, 10, -7] (unitCoordinates .central z)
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
      have hf := p.area_ge 0 2 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 2 8 (by decide) (by decide) (by decide)]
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
      have hf := p.area_ge 3 4 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,4,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 6 (by decide) (by decide) (by decide)]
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
      have hf := p.area_ge 3 1 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,1,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 1 7 (by decide) (by decide) (by decide)]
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
      have hf := p.area_le 3 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 6 8 (by decide) (by decide) (by decide)]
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
      have hf := p.area_le 5 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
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
      have hf := p.area_ge 1 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 1 7 8 (by decide) (by decide) (by decide)]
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

theorem geometryX0115 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsX0115) : False := by
  have p := q.lower
  have hbox := p.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := p.diagonal_sums .central (by norm_num [Box.rho]; exact hfloor)
  apply X0115_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsX0115, List.forall_mem_cons]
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
        4 5 7 8 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 7) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 5 7 (by decide) (by decide) (by decide)]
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
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        0 6 5 1 7 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,6,5)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,5,1)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,1,0)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,6)) from Bracket.read_sound hs (by decide +kernel))⟩
        ⟨(show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,5,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,1,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,7)) from Bracket.read_sound hs (by decide +kernel))⟩ ⟨(show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,5,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,1,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 6 5 (by decide) (by decide) (by decide), eval_det_at .central 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 6 5 1 7 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (2,6,5)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,5,1)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,1,2)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,2,6)) from Bracket.read_sound hs (by decide +kernel))⟩
        ⟨(show OrientHolds true (Bracket.eval W (2,6,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,5,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,1,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,2,7)) from Bracket.read_sound hs (by decide +kernel))⟩ ⟨(show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,5,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,1,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,2,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 6 5 (by decide) (by decide) (by decide), eval_det_at .central 2 5 1 (by decide) (by decide) (by decide)]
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
        4 9 5 7 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (4,9,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,5,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,4,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 4 9 5 (by decide) (by decide) (by decide), eval_det_at .central 4 5 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 1 7 6 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (5,1,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,5,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide), eval_det_at .central 5 7 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 7 6 9 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (5,7,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,9,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,5,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 5 7 6 (by decide) (by decide) (by decide), eval_det_at .central 5 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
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
      have hf := p.area_ge 0 4 1 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,4,1)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 1 (by decide) (by decide) (by decide)]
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
      have hf := p.area_ge 0 6 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 6 9 (by decide) (by decide) (by decide)]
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
      have hf := p.area_le 2 5 6 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (2,5,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 5 6 (by decide) (by decide) (by decide)]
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
      have hf := p.area_le 2 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (2,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 7 8 (by decide) (by decide) (by decide)]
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
      have hf := p.area_ge 3 1 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,1,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 1 7 (by decide) (by decide) (by decide)]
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
      have hf := p.area_le 3 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (3,6,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 6 8 (by decide) (by decide) (by decide)]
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
      have hf := p.area_ge 5 1 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,1,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 5 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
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
      have hf := p.area_le 6 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (6,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 6 7 8 (by decide) (by decide) (by decide)]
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

theorem geometryX0117 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsX0117) : False := by
  have p := q.lower
  have hbox := p.central_box hP hQ
  obtain ⟨hfloor', hprod⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := p.diagonal_sums .central (by norm_num [Box.rho]; exact hfloor)
  apply X0117_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsX0117, List.forall_mem_cons]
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
        2 4 9 6 (by decide) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 2 4 9 (by decide) (by decide) (by decide)]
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
        5 7 6 8 (by decide) (triangleTests_sound (a := 5) (b := 7) (c := 6) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 6 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 5) (V 6) (V 7)] at hf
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
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 4 9 7 6 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (2,4,9)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (4,9,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,7,2)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,2,4)) from Bracket.read_sound hs (by decide +kernel))⟩
        ⟨(show OrientHolds true (Bracket.eval W (2,4,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (4,9,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,7,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,2,6)) from Bracket.read_sound hs (by decide +kernel))⟩ ⟨(show OrientHolds true (Bracket.eval W (2,4,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (4,9,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,7,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,2,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 4 9 (by decide) (by decide) (by decide), eval_det_at .central 2 9 7 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 6 5 1 7 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (2,6,5)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,5,1)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,1,2)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,2,6)) from Bracket.read_sound hs (by decide +kernel))⟩
        ⟨(show OrientHolds true (Bracket.eval W (2,6,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,5,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,1,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,2,7)) from Bracket.read_sound hs (by decide +kernel))⟩ ⟨(show OrientHolds true (Bracket.eval W (2,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,5,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,1,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,2,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 6 5 (by decide) (by decide) (by decide), eval_det_at .central 2 5 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 6 8 1 7 (by decide) ⟨(show OrientHolds true (Bracket.eval W (2,6,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,8,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,1,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,2,7)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 2 6 8 (by decide) (by decide) (by decide), eval_det_at .central 2 8 1 (by decide) (by decide) (by decide)]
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
        5 1 7 6 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (5,1,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,5,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 5 1 7 (by decide) (by decide) (by decide), eval_det_at .central 5 7 6 (by decide) (by decide) (by decide)]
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
      have hf := p.area_le 0 4 6 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,4,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 4 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 1 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,1,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 1 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 6 8 (by decide) (by decide) (by decide)]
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
      have hf := p.area_ge 3 5 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,5,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 5 8 (by decide) (by decide) (by decide)]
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
      have hf := p.area_ge 4 5 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (4,5,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 5 6 (by decide) (by decide) (by decide)]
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
      have hf := p.area_le 4 6 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 6 9 (by decide) (by decide) (by decide)]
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
      have hf := p.area_ge 5 1 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,1,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 5 1 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 5 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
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
      have hf := p.area_ge 1 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 1 7 8 (by decide) (by decide) (by decide)]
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
      have hf := (top_costs p 3 q.topS).2.2.2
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

theorem geometryX0119 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsX0119) : False := by
  have p := q.lower
  have hbox := p.central_box hP hQ
  obtain ⟨hfloor', -⟩ := central_support_area_closed p.anchors p.square
    p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  have hfloor := hfloor'.le
  have hsums := p.diagonal_sums .central (by norm_num [Box.rho]; exact hfloor)
  apply X0119_false (unitCoordinates .central z) (unitCoordinates_mem hbox)
  simp only [factorsX0119, List.forall_mem_cons]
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
        0 2 3 4 6 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,2,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (2,3,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,4,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (4,0,6)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .central 0 2 3 (by decide) (by decide) (by decide), eval_det_at .central 0 3 4 (by decide) (by decide) (by decide)]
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
  · exact squareFactor_nonneg .central (4) [1, -1, 0, -10, -2, 2, -7, 0, 3, -7, -3, 8, 1, 5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (7) [1, -2, 1, -5, -4, 2, -2, 1, 1, 1, 10, -9, -4, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [1, -1, 0, 7, 0, -1, -1, 2, 1, -3, 10, -8, 3, -6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (6) [-1, -3, 1, -3, -10, -2, 6, 1, -1, -4, 3, 1, -6, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [0, -3, 0, -10, -4, 1, 1, -1, 1, 4, -1, 3, -5, 3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [0, 0, 0, 2, 1, 0, 1, 0, 0, 10, 3, -7, -6, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (6) [2, -2, 1, 0, -4, 2, -1, 2, -1, 4, 10, -6, -5, -4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-1, -3, 0, -10, 0, 0, -4, 1, 0, 4, -1, 5, -3, 3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (7) [-2, -2, 1, -10, -9, 2, -6, -1, 3, 2, 7, 3, -4, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (7) [-3, 1, 1, -9, -7, -1, -10, 0, 0, -9, 8, 6, 4, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-1, 0, 0, -10, -2, 3, -2, 1, -1, 5, -2, -1, 0, 4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [-1, -4, 0, -6, -3, 3, 4, 0, -3, 10, 3, -5, -9, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (8) [1, -3, 1, -10, -10, 3, -3, 1, 0, 2, 9, 2, -5, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [-1, -3, 0, -5, -1, 2, 2, 0, -1, 10, 2, -4, -8, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [0, -1, 0, 1, -1, 0, 0, 2, -1, 8, 4, -10, -2, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [0, -3, 0, -4, -4, 1, 10, 1, 0, -4, 2, 0, -7, 3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (6) [-2, -2, 1, 6, -4, 3, -9, 0, 5, -2, 10, 7, -5, -6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [1, 1, 1, 2, -5, 0, -10, 1, 2, -2, -2, 4, 2, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [2, 1, 0, 3, 1, 3, -7, -2, 0, 8, 9, -10, 0, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (8) [5, -5, 1, 1, -1, -2, 10, 3, 0, -4, -8, -2, -8, -3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (9) [5, -8, 1, 1, -1, -2, 10, 4, 2, -4, -7, -4, -9, -3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-1, 1, 0, -10, -8, 1, -1, 0, 3, 1, 1, 1, 0, 3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (7) [2, -8, 1, 4, -10, 0, -8, 1, -7, -10, 5, 7, 4, -2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [0, 0, 0, 2, -5, 2, 0, 0, 3, -3, -1, -5, -5, 10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [0, -3, 0, 3, -6, 1, -10, 0, 0, 2, 2, 0, 2, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [4, 3, 0, -7, 8, -2, -10, -1, -2, -2, 7, -7, -5, 8] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [0, 0, 1, 4, -7, -2, 5, -1, 5, 2, 5, -6, -10, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-2, 1, 0, -1, -7, 1, -7, -1, -3, 1, -1, 7, -6, 10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [0, 3, 0, -10, 3, -2, -1, -2, 1, 0, 1, 0, 1, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [6, 3, 0, 8, -10, 3, -10, -1, -6, 1, 3, 0, 9, -5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [2, 0, 0, 8, -7, 1, 3, -2, 7, 3, 7, -10, 2, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-1, -2, 0, 4, -8, 4, 1, -2, -3, 10, -1, 3, -1, -7] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [1, 3, 0, -2, 1, 0, -6, 1, 1, -3, 8, 0, -10, 10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [0, 0, 0, 2, 2, 0, -4, 4, -4, 2, -10, 6, 3, -4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [1, 0, 0, 5, 0, 1, 0, 0, -1, 5, -10, 4, 6, -10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [0, 0, 0, 3, -4, 4, 3, 0, -3, -10, 2, 5, 3, -4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [2, 2, 0, -6, 7, -5, -1, 3, 2, -10, 0, -2, -3, 9] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [0, -2, 1, -5, 3, -5, 4, -1, 1, -3, 3, -5, -10, 5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (6) [-1, 0, 1, -5, -8, 4, -5, 0, -1, 0, 10, -7, -3, 5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [2, 2, 0, -8, -1, -3, 1, -3, -6, 1, -9, 10, -3, -3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [1, 2, 0, -2, -1, -3, 0, -1, -2, 10, -5, -4, -4, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [4, 1, 1, 6, -2, -3, 2, 1, 0, -10, 2, -3, 4, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [5, -2, 0, 0, 2, -4, -5, -1, -1, 10, 2, -5, -8, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [-1, -2, 0, -4, -8, 2, 5, -1, 2, -10, 4, -2, -2, 6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-3, 3, -1, -10, 2, 2, -2, -3, 0, -3, -3, 3, 1, 5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [0, 1, 1, -4, -1, 2, 0, 1, 1, -10, -1, 6, 2, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (8) [-9, -10, -3, -9, -2, -8, 10, -2, -8, 0, 5, -7, -10, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [-1, -3, 0, -9, -2, -2, 2, -1, 2, 0, -3, -7, -4, 10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-2, -1, -1, -6, -5, -1, 5, -2, 2, 1, -2, 10, -2, -3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (9) [-6, 4, -2, 1, -10, -1, 4, -3, 8, 2, 10, -6, -3, -8] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-1, -4, -3, -1, -5, 1, 4, -1, -5, 9, 7, 4, -3, -10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [0, -2, 0, -10, 8, -2, 4, 0, -1, -9, -4, -3, 3, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (7) [5, 6, 1, -3, -10, 5, -4, 0, -9, -5, 0, 4, 8, -7] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [1, -3, -1, -7, 10, 1, -4, 3, -2, -4, -2, 2, -4, 5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [-1, -1, 1, 3, 7, -2, 7, -1, -2, -1, -4, -10, 0, -4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [-2, -3, 0, 2, -5, -4, 9, 0, 0, -3, -4, -10, 0, 3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-2, 1, -1, -1, 0, -3, 3, 1, -3, 8, 10, 0, -7, -6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (6) [7, -8, 4, -4, 5, -9, -10, 5, -1, 3, 4, 1, -2, -5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [-1, 4, 1, 3, 3, -2, -6, 2, 2, -2, -5, -10, 2, 7] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [4, 2, -1, -3, -3, 0, 2, 2, -2, 10, 1, 1, -7, -7] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-3, 0, 0, -3, 8, -4, 10, -2, -3, -5, -2, 2, -6, -3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (9) [3, 4, 7, 6, -4, 4, -5, 2, -7, -9, 1, 0, 7, -10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [3, -6, 0, 3, 4, -2, 2, 6, -2, -5, -1, -10, -4, 9] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (8) [0, 9, 6, 5, 0, 6, -8, -5, -1, -5, -10, -3, 6, -4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [-5, -2, 0, -1, -10, 2, 1, 3, 0, 0, 4, -5, -2, 5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (6) [-4, -1, 2, -10, 1, 4, -6, 0, 1, -8, -4, -7, 7, 7] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-2, -1, 0, -7, 4, 4, -10, -1, -2, 0, 3, -2, 7, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [1, 7, -1, -10, 2, -7, -1, 3, 0, 1, -5, 6, 4, -6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [1, 3, 1, 10, -5, -2, -2, 1, -5, -4, -3, 0, 3, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [-1, 5, -2, -10, 3, -7, -2, 2, 3, 2, -5, 3, 3, -3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (10) [1, 1, 8, -3, 3, 4, -7, 3, 5, -8, -4, -7, -3, 5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [2, -3, 2, -10, -8, 5, 1, -4, -4, 0, 5, -1, 3, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [2, 3, 1, -8, -4, 1, -1, -1, -3, -10, -2, 5, 7, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [-8, -3, -5, -6, 3, -5, 0, 1, 10, 8, -4, -8, -10, 8] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [4, 4, 1, 2, -3, 1, 2, 2, -4, -2, 3, 4, 5, -10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [1, 0, 0, -1, 3, -1, -5, 0, -2, -8, 7, -9, 10, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [5, -4, -1, -10, -3, 3, 6, -5, 4, 10, -9, 4, -5, -2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (6) [-3, -2, -2, -3, -5, -1, 5, -3, 0, 0, -2, 3, 3, -10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (6) [-1, -1, -5, -2, -4, 3, 10, 5, 5, 8, 1, -5, -9, -6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (10) [-3, -1, 1, -3, -5, 6, -8, -1, 2, -1, 5, 3, -8, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [1, 1, -1, 1, -6, -2, 4, 0, -4, 6, -10, 2, -1, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [2, 2, -1, -5, -10, 5, 1, 1, 2, 2, 7, 2, 0, -5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [2, 0, 0, -10, -7, -2, 3, 1, -3, -5, -2, -5, 10, 4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (7) [3, 3, 5, -6, 0, 4, 0, -2, 2, -3, -10, 0, -2, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [10, 1, 7, -2, 6, 1, -6, 7, 4, -8, 0, -4, -6, 10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [0, -4, 3, 10, 1, -1, -2, 3, 0, -4, -6, -2, 8, -6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [-1, 0, 0, -3, -1, 0, -3, -1, -1, 5, 2, -10, 1, 3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [-2, 1, -6, 9, -1, 4, -8, 0, 3, -10, 9, -2, 10, -8] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [-2, -5, 6, -2, -1, -5, -1, 6, -1, 4, -10, -10, 6, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (5) [-1, 5, -6, -10, 0, 5, -8, -5, 6, 5, 1, 1, 1, -2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [1, 2, 0, 1, -3, 2, -3, 2, -3, 2, -2, -10, 4, 6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [3, 4, -1, -2, -8, -1, 10, 1, -4, -4, -7, 3, 3, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-1, -6, 0, 10, -5, 0, 2, -1, 3, 8, -9, -2, -7, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (6) [-6, 0, -3, -6, -4, 2, -4, -5, 3, 10, -1, -6, -3, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (6) [-9, -9, -5, -1, -6, -6, -8, 0, 7, 10, 1, 7, -5, -5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [-2, -7, 10, 6, 9, -9, 1, -4, 1, 6, -4, -8, -2, -7] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [-1, -2, 0, -6, -10, 0, 6, 0, -1, 7, 0, 2, -5, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [4, 0, 1, -6, 8, 2, 9, -4, 1, -5, -7, 1, 0, -10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [2, 8, -4, -10, 1, 6, -7, -4, 4, 1, 2, 0, 3, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (10) [-10, 0, 2, 2, -7, 5, 0, -3, 5, -5, 3, -3, 3, -9] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (6) [5, 1, 0, -2, -10, -5, 2, 8, -2, -3, 5, -2, -4, 4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [5, -4, 3, -1, 4, 2, -7, -1, 3, -10, 3, 2, -2, 4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-2, 3, -7, 5, -2, 2, -2, 0, 4, -8, 10, 0, 7, -6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [0, -2, -1, 3, -9, 0, 7, 0, 0, -3, 10, -10, -4, 4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [2, -3, 1, -1, 3, -3, -6, -3, 0, -10, 3, -3, 2, 4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [2, 0, -8, -7, 0, 2, 3, 6, -3, 6, 8, -2, -10, -1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [1, -3, 9, -4, 8, -1, 0, -8, 8, -10, -9, 9, -1, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [0, 2, 5, 2, 4, -10, 9, -1, -1, 8, -1, -7, -6, -5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-7, -1, -2, -10, -5, -3, 5, -2, 2, 3, -5, 3, -2, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [2, 1, -2, 10, 3, 3, -2, -3, 2, 0, -3, -2, 1, -5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [-3, 1, -4, 2, 0, -5, -5, 5, -3, 3, 10, -5, -3, 0] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [4, 0, 5, 2, 3, 1, -10, 3, 1, -9, 4, 0, 4, 1] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (7) [-3, -4, 2, -10, 0, -7, 1, 2, -3, 1, 0, -5, -8, 6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (4) [-6, -2, -1, -1, -8, -3, 10, -1, -3, -3, -2, -1, -5, 5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [1, 0, 4, 0, 2, 1, -2, 1, -4, -2, 8, -10, -2, 4] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [0, -1, 0, -8, -10, 1, 10, 2, 3, 7, 6, -3, -8, 2] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [-1, -2, 0, -10, -4, 0, 0, 0, 1, 3, 4, -8, -1, 6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [3, 4, 0, 4, 5, -1, -10, 2, -1, -9, -4, 2, 3, 5] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [1, -1, 0, -1, -3, 1, -4, 1, 5, -6, 10, -9, -2, 9] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (9) [1, 1, 1, 3, -9, 0, -9, 0, -9, -2, 4, 0, 8, -10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (6) [1, -4, 0, 2, -10, 1, -6, 1, -8, 7, 1, -5, 7, -6] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (2) [1, 0, 0, 4, 2, 0, -10, 2, 1, -1, 1, -3, 0, 3] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (1) [2, 1, 0, 3, 3, -1, -6, 2, 1, -10, -2, -7, 4, 9] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (0) [3, 0, 0, 6, 0, 1, -10, 2, -2, -8, 2, 0, -1, 10] (unitCoordinates .central z)
  refine ⟨?_, ?_⟩
  · exact squareFactor_nonneg .central (3) [1, 1, 0, 5, -6, 0, 6, 1, -1, 7, 8, -10, -4, -4] (unitCoordinates .central z)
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
      have hf := p.area_le 0 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 0 7 8 (by decide) (by decide) (by decide)]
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
      have hf := p.area_ge 3 4 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,4,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 4 6 (by decide) (by decide) (by decide)]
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
      have hf := p.area_ge 3 5 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,5,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 3 5 8 (by decide) (by decide) (by decide)]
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
      have hf := p.area_le 4 5 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (4,5,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 4 5 9 (by decide) (by decide) (by decide)]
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
      have hf := p.area_le 5 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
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
      have hf := p.area_ge 1 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .central 1 7 8 (by decide) (by decide) (by decide)]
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

end

end Heilbronn.Ten.SixBoundary.TwoLowerTop
