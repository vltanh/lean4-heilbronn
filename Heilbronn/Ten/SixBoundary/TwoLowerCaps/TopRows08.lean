module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Costs
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.TopTraceData
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.TopGeometry
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.TopTables08

/-! Geometric verification of the mixed exterior factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Cert.Expr Cover SignTrace TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

section

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem geometryX0040 (q : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsX0040) : False := by
  have p := q.lower
  have hB := (triangleTests_sound (a := 2) (b := 3) (c := 6) (x := 7) hs (by decide +kernel))
  have hbox := p.narrow_box hP hQ hB
  obtain ⟨-,-,hratio',-⟩ := p.narrow_constraints hP hB
  have hmix := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  apply X0040_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsX0040, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        3 4 8 9 (by decide) (triangleTests_sound (a := 3) (b := 4) (c := 8) (x := 9) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 3 4 8 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 10 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 21 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 22 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 23 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 4 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 8 (by decide)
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
      have hf := p.area_ge 5 1 8 (by decide) (by decide) (by decide)
        (show OrientHolds true (Bracket.eval W (5,1,8)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 5 1 8 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := q.top_pair_area
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.1
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have ht := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance 5 4 8 9 (by decide) (triangleTests_sound (a := 5) (b := 4) (c := 8) (x := 9) hs (by decide +kernel))
      change 3 * (93/1000 : ℝ) ≤ sarea (f,1) (1,e) (X 2) at ht
      rw [sarea_swap₁₂] at ht
      have hf := (top_costs_of_clearance p.anchors (p.square 2) q.capR ht).2.2.1
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have ht := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance 5 4 8 9 (by decide) (triangleTests_sound (a := 5) (b := 4) (c := 8) (x := 9) hs (by decide +kernel))
      change 3 * (93/1000 : ℝ) ≤ sarea (f,1) (1,e) (X 2) at ht
      rw [sarea_swap₁₂] at ht
      have hf := (top_costs_of_clearance p.anchors (p.square 2) q.capR ht).2.2.2
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have ht := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance 5 4 8 9 (by decide) (triangleTests_sound (a := 5) (b := 4) (c := 8) (x := 9) hs (by decide +kernel))
      change 3 * (93/1000 : ℝ) ≤ sarea (f,1) (1,e) (X 2) at ht
      rw [sarea_swap₁₂] at ht
      have hf := (top_costs_of_clearance p.anchors (p.square 2) q.capR ht).1
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have ht := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance 5 4 8 9 (by decide) (triangleTests_sound (a := 5) (b := 4) (c := 8) (x := 9) hs (by decide +kernel))
      change 3 * (93/1000 : ℝ) ≤ sarea (f,1) (1,e) (X 2) at ht
      rw [sarea_swap₁₂] at ht
      have hf := (top_costs_of_clearance p.anchors (p.square 2) q.capR ht).2.1
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryX0041 (q : Placement a h b c e f X .topTop)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hs : AllHold (SFact.Holds W) signsX0041) : False := by
  have p := q.lower
  have hB := (triangleTests_sound (a := 2) (b := 3) (c := 6) (x := 7) hs (by decide +kernel))
  have hbox := p.narrow_box hP hQ hB
  obtain ⟨hfloor,-,-,-⟩ := p.narrow_constraints hP hB
  apply X0041_false (unitCoordinates .narrow z) (unitCoordinates_mem hbox)
  simp only [factorsX0041, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        4 9 5 8 (by decide) (triangleTests_sound (a := 4) (b := 9) (c := 5) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 4 5 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      rw [sarea_swap₂₃ (V 4) (V 5) (V 9)] at hf
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        5 1 9 8 (by decide) (triangleTests_sound (a := 5) (b := 1) (c := 9) (x := 8) hs (by decide +kernel))
      simp only [triangleFactor, eval_minus, eval_signed, eval_k]
      rw [eval_det_at .narrow 5 1 9 (by decide) (by decide) (by decide)]
      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 10 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 25 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 27 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 4 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 8 (by decide)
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
      have hf := hfloor
      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have ht := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance 5 4 9 8 (by decide) (triangleTests_sound (a := 5) (b := 4) (c := 9) (x := 8) hs (by decide +kernel))
      change 3 * (93/1000 : ℝ) ≤ sarea (f,1) (1,e) (X 3) at ht
      rw [sarea_swap₁₂] at ht
      have hf := (top_costs_of_clearance p.anchors (p.square 3) q.capS ht).2.2.2
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have ht := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance 5 4 9 8 (by decide) (triangleTests_sound (a := 5) (b := 4) (c := 9) (x := 8) hs (by decide +kernel))
      change 3 * (93/1000 : ℝ) ≤ sarea (f,1) (1,e) (X 3) at ht
      rw [sarea_swap₁₂] at ht
      have hf := (top_costs_of_clearance p.anchors (p.square 3) q.capS ht).1
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have ht := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance 5 4 9 8 (by decide) (triangleTests_sound (a := 5) (b := 4) (c := 9) (x := 8) hs (by decide +kernel))
      change 3 * (93/1000 : ℝ) ≤ sarea (f,1) (1,e) (X 3) at ht
      rw [sarea_swap₁₂] at ht
      have hf := (top_costs_of_clearance p.anchors (p.square 3) q.capS ht).2.1
      norm_num [eval_coordinate, physical, s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

end

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
