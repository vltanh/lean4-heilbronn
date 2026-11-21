module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Costs
public import Heilbronn.Ten.SixBoundary.TwoLowerSide.TraceData
public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Tables03

/-! Geometric verification of the two-lower side-cap leaf factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cert.Expr Cover SignTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 0

section

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem geometryX0016 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsX0016) : False := by
  have hbox := p.mixed_box hP hQ
  have hfloor := mixed_support_area p.anchors p.clearance (by decide)
    p.lowerP p.lowerQ hP hQ
  have hsums := p.diagonal_sums .mixed (by norm_num [Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply X0016_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsX0016, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 2 1 6 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 1) (x := 6) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 2 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (show OrientHolds true (Bracket.eval W (0,7,6)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (1,7,6)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 1).1-(X 0).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 9 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (show OrientHolds true (Bracket.eval W (0,9,6)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (1,9,6)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 3).1-(X 0).1 at hf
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
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 7 1 6 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,2,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (2,7,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,1,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,6)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .mixed 0 2 7 (by decide) (by decide) (by decide), eval_det_at .mixed 0 7 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 3 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 2 3 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 2 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 4 1 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,4,1)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 1 6 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,1,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 1 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 6 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 7 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,7,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 3 5 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,3,5)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 3 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,3,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 3 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 1 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,1,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 1 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 2 6 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (2,6,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 3 4 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 4 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 1 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,1,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 1 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 3 6 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (3,6,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 4 5 1 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (4,5,1)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 4 5 1 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 4 6 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (4,6,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 4 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 1 6 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (1,6,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 1 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 6 7 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (6,7,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 6 7 9 (by decide) (by decide) (by decide)]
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
      have hf := p.right_costs.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.right_costs.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hsums.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryX0017 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsX0017) : False := by
  have hbox := p.mixed_box hP hQ
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply X0017_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsX0017, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        4 6 9 7 8 (by decide) (triangleTests_sound (a := 4) (b := 6) (c := 9) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 6) (c := 9) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 4 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 9 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (show OrientHolds true (Bracket.eval W (0,9,6)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (1,9,6)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 3).1-(X 0).1 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 25 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 26 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 9 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hmix.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 3 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 2 3 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 2 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 1 6 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,1,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 1 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 3 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,3,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 3 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 1 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,1,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 1 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 4 5 1 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (4,5,1)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 4 5 1 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.right_costs.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.right_costs.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryX0027 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsX0027) : False := by
  have hbox := p.mixed_box hP hQ
  apply X0027_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsX0027, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 9 6 7 8 (by decide) (triangleTests_sound (a := 3) (b := 9) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 6) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 3) (V 6) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 25 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 27 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 4 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.right_costs.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.right_costs.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.right_costs.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryX0028 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsX0028) : False := by
  have hbox := p.mixed_box hP hQ
  apply X0028_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsX0028, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        3 9 6 7 8 (by decide) (triangleTests_sound (a := 3) (b := 9) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 6) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 3) (V 6) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 25 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 27 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 4 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.right_costs.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.right_costs.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.right_costs.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryX0029 (p : Placement a h b c e f X .right)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsX0029) : False := by
  have hbox := p.mixed_box hP hQ
  have hfloor := mixed_support_area p.anchors p.clearance (by decide)
    p.lowerP p.lowerQ hP hQ
  have hsums := p.diagonal_sums .mixed (by norm_num [Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply X0029_false (unitCoordinates .mixed z) (unitCoordinates_mem hbox)
  simp only [factorsX0029, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 2 1 6 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 1) (x := 6) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 2 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        0 3 1 6 7 (by decide) (triangleTests_sound (a := 0) (b := 3) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 1) (x := 7) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 3 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.horizontal_gap 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (show OrientHolds true (Bracket.eval W (0,7,6)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (1,7,6)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 1).1-(X 0).1 at hf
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
  · exact boxFactor_nonneg hbox 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 17 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 18 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 24 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 25 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 26 (by decide)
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
  · exact by
      have hf := hmix.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hmix.2.2
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 3 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 2 3 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 2 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 3 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,3,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 1 6 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,1,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 0 1 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 3 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,3,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 2 3 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 3 4 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 4 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 1 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,1,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 1 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 3 6 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (3,6,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 3 7 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 3 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 4 5 1 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (4,5,1)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 4 5 1 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 6 7 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (6,7,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .mixed 6 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.2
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
      have hf := hsums.2.2.2
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.right_costs.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.right_costs.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.right_costs.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.right_costs.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

end

end Heilbronn.Ten.SixBoundary.TwoLowerSide
