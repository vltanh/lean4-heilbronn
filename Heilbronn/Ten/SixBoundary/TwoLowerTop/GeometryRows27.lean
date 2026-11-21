module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Costs
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.TraceData
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Tables27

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

theorem geometryX0250 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsX0250) : False := by
  have p := q.lower
  have hB := (triangleTests_sound (a := 2) (b := 3) (c := 6) (x := 7) hs (by decide +kernel))
  have hbox := p.narrow_box hP hQ hB
  obtain ⟨hfloor,hratio,hratio',-⟩ := p.narrow_constraints hP hB
  have hsums := p.diagonal_sums .narrow (by norm_num [Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply X0250_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsX0250, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 6 (by decide) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 6 7 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 6) (x := 7) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 1 8 (by decide) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 3 4 1 (by decide) (by decide) (by decide)]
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
      have hf := p.horizontal_gap 8 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (show OrientHolds true (Bracket.eval W (0,8,6)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (1,8,6)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 2).1-(X 0).1 at hf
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
      have hf := p.vertical_gap 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (show OrientHolds true (Bracket.eval W (2,7,6)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,6)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 0).2-(X 1).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (show OrientHolds true (Bracket.eval W (2,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 2).2-(X 1).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (show OrientHolds true (Bracket.eval W (2,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 3).2-(X 1).2 at hf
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
      have hf := hmix.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 6 7 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,2,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (2,3,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,6,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,0,7)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 0 2 3 (by decide) (by decide) (by decide), eval_det_at .narrow 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hratio'
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hratio
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 3 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 2 3 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 2 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 3 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,3,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 1 6 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,1,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 1 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 6 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 3 5 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,3,5)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 3 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,3,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 3 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 4 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,4,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 4 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 2 5 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (2,5,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 5 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 1 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,1,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 1 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 7 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,7,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 4 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 3 4 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 3 1 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (3,1,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 3 1 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 6 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,6,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 3 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 3 7 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 3 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 4 5 1 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (4,5,1)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 4 5 1 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 4 5 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (4,5,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 4 5 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 4 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 4 6 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 1 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,1,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 5 1 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 5 6 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 6 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 5 6 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 5 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 7 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (7,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 7 8 9 (by decide) (by decide) (by decide)]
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

theorem geometryX0251 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsX0251) : False := by
  have p := q.lower
  have hB := (triangleTests_sound (a := 2) (b := 3) (c := 6) (x := 7) hs (by decide +kernel))
  have hbox := p.narrow_box hP hQ hB
  obtain ⟨-,hratio,-,-⟩ := p.narrow_constraints hP hB
  apply X0251_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsX0251, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 4 6 7 8 (by decide) (triangleTests_sound (a := 2) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 6) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 4 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 10 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 25 (by decide)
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
      have hf := hratio
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 3 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 2 3 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 1 6 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,1,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 1 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 1 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,1,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 1 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 1 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,1,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 5 1 9 (by decide) (by decide) (by decide)]
      norm_num [s]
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
      have hf := (top_costs p 3 q.topS).2.2.2
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := (top_costs p 3 q.topS).2.1
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryX0254 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsX0254) : False := by
  have p := q.lower
  have hB := (triangleTests_sound (a := 2) (b := 3) (c := 6) (x := 7) hs (by decide +kernel))
  have hbox := p.narrow_box hP hQ hB
  obtain ⟨hfloor,hratio,hratio',-⟩ := p.narrow_constraints hP hB
  have hsums := p.diagonal_sums .narrow (by norm_num [Box.rho]; exact hfloor)
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply X0254_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsX0254, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 4 1 6 (by decide) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 5 7 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 5) (x := 7) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 9 6 8 (by decide) (triangleTests_sound (a := 4) (b := 9) (c := 6) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 4 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 4) (V 6) (V 9)] at hf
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
      have hf := p.horizontal_gap 8 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).1 (show OrientHolds true (Bracket.eval W (0,8,6)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (1,8,6)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 2).1-(X 0).1 at hf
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
      have hf := p.vertical_gap 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (show OrientHolds true (Bracket.eval W (2,7,6)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,6)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 0).2-(X 1).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (show OrientHolds true (Bracket.eval W (2,7,8)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 2).2-(X 1).2 at hf
      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,
        Box.lower, Box.upper, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.vertical_gap 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
        (box_spans hbox).2 (show OrientHolds true (Bracket.eval W (2,7,9)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds false (Bracket.eval W (3,7,9)) from Bracket.read_sound hs (by decide +kernel))
      change _ ≤ (X 3).2-(X 1).2 at hf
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
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        0 2 3 6 7 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,2,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (2,3,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,6,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,0,7)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 0 2 3 (by decide) (by decide) (by decide), eval_det_at .narrow 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 4 9 7 (by decide) ⟨(show OrientHolds true (Bracket.eval W (2,3,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,4,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (4,9,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,2,7)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 2 3 4 (by decide) (by decide) (by decide), eval_det_at .narrow 2 4 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        2 3 8 6 7 (by decide) ⟨(show OrientHolds true (Bracket.eval W (2,3,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,8,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,6,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,2,7)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 2 3 8 (by decide) (by decide) (by decide), eval_det_at .narrow 2 8 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 3 9 6 7 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (2,3,9)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,9,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,6,2)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,2,3)) from Bracket.read_sound hs (by decide +kernel))⟩
        ⟨(show OrientHolds true (Bracket.eval W (2,3,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,9,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,6,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,2,7)) from Bracket.read_sound hs (by decide +kernel))⟩ ⟨(show OrientHolds true (Bracket.eval W (2,3,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,9,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,2,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 2 3 9 (by decide) (by decide) (by decide), eval_det_at .narrow 2 9 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance
        5 1 7 9 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (5,1,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,7,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,9,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (9,5,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 5 1 7 (by decide) (by decide) (by decide), eval_det_at .narrow 5 7 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := q.upper_area_bound
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hratio'
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hratio
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 3 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 2 3 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 2 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 2 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 3 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,3,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 3 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 1 6 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,1,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 1 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 6 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 6 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 6 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 6 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 3 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,3,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 3 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 3 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,3,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 3 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 2 5 7 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (2,5,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 5 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 1 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,1,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 1 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 7 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,7,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 7 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 7 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,7,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 7 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 4 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,4,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 3 4 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 4 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,4,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 3 4 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 4 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 3 4 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 3 1 8 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (3,1,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 3 1 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 6 7 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,6,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 3 6 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 4 5 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (4,5,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 4 5 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 4 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (4,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 4 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 1 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,1,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 5 1 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 5 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 6 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (6,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 6 8 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 7 8 9 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (7,8,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 7 8 9 (by decide) (by decide) (by decide)]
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

theorem geometryX0255 (q : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsX0255) : False := by
  have p := q.lower
  have hB := (triangleTests_sound (a := 2) (b := 3) (c := 6) (x := 7) hs (by decide +kernel))
  have hbox := p.narrow_box hP hQ hB
  obtain ⟨-,hratio,hratio',-⟩ := p.narrow_constraints hP hB
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply X0255_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsX0255, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        2 3 6 7 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 6) (x := 7) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 3 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance
        2 9 6 7 8 (by decide) (triangleTests_sound (a := 2) (b := 9) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 9) (c := 6) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 6 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 2) (V 6) (V 9)] at hf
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
      have hf := hmix.2.2
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.two_quad_cost (t := .affine) p.clearance
        2 4 5 6 7 8 (by decide) ⟨(show OrientHolds true (Bracket.eval W (2,4,5)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (4,5,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,6,2)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,2,4)) from Bracket.read_sound hs (by decide +kernel))⟩
        ⟨(show OrientHolds true (Bracket.eval W (2,4,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (4,5,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,6,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,2,7)) from Bracket.read_sound hs (by decide +kernel))⟩ ⟨(show OrientHolds true (Bracket.eval W (2,4,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (4,5,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (6,2,8)) from Bracket.read_sound hs (by decide +kernel))⟩
      simp only [quadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_det_at .narrow 2 4 5 (by decide) (by decide) (by decide), eval_det_at .narrow 2 5 6 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hratio'
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := hratio
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 3 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 2 3 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 1 6 (by decide) (by decide) (by decide)
        (show OrientHolds false (Bracket.eval W (0,1,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 0 1 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 4 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,4,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 4 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 1 6 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (2,1,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 2 1 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 4 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 3 4 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 1 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,1,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 5 1 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 6 9 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,6,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 5 6 9 (by decide) (by decide) (by decide)]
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
      have hf := (top_costs p 3 q.topS).1
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := (top_costs p 3 q.topS).2.1
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

end

end Heilbronn.Ten.SixBoundary.TwoLowerTop
