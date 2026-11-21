module

public import Heilbronn.Ten.SixBoundary.SidePairCases.Tables
public import Heilbronn.Ten.SixBoundary.SidePairCases.TopTrace

/-! Geometric verification of the factors in the three side-pair sums. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.SidePairCases

open Cover SignTrace Cert.Expr
open TwoLowerSide (physical vertices)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X

theorem geometryOpposite (p : Setting a h b c e f X .opposite)
    : False := by
  have hbox := p.opposite_box
  obtain ⟨hABC,_,_,hABH,_,_,_,_,_,_,_,hBCF,_,_,_,_,_,_,_,_⟩ := Nine.SixBoundaryHull.anchor_triples p.anchors
  have hAHS : sarea (0,a) (0,h) (X 3) < 0 := by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr (p.bottom_signs 3).2.2
  have hBCQ := (p.bottom_signs 1).2.1
  have huQ := p.above_sum p.four_floor 1 (right_signs p.anchors (p.square 1) p.rightQ).2.2.2.2.2.2
  have huS := p.above_sum p.four_floor 3 (left_signs p.anchors (p.square 3) p.outer).2.2.2.2.2.2
  apply rowOpposite_false (unitCoordinates .opposite (physical a h b c e f X)) (unitCoordinates_mem hbox)
  simp only [factorsOpposite,List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.side_area
      change 3*(93/1000) ≤ sarea (V 4) (V 3) (V 7) at hf
      rw [sarea_swap₁₂] at hf
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .opposite 3 4 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.pentagon 3 4 5 9 2 (by decide) p.opposite_pentagons.1
      simp only [pentagonFactor,eval_minus,eval_times,eval_k]
      rw [eval_det_at .opposite 3 9 2 (by decide) (by decide) (by decide),eval_det_at .opposite 3 4 2 (by decide) (by decide) (by decide),eval_det_at .opposite 3 4 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.pentagon 9 2 3 7 4 (by decide) p.opposite_pentagons.2
      simp only [pentagonFactor,eval_minus,eval_times,eval_k]
      rw [eval_det_at .opposite 9 7 4 (by decide) (by decide) (by decide),eval_det_at .opposite 9 2 4 (by decide) (by decide) (by decide),eval_det_at .opposite 9 2 7 (by decide) (by decide) (by decide)]
      norm_num [s]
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
  · exact boxFactor_nonneg hbox 24 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 25 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 27 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 2 (by decide)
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
      have hf := p.left_costs.2.2.2.2
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance 2 3 7 4 8
        (by decide) p.in_quad_BCQE
      simp only [quadFactor,eval_minus,eval_plus,eval_k]
      rw [eval_det_at .opposite 2 3 7 (by decide) (by decide) (by decide),eval_det_at .opposite 2 7 4 (by decide) (by decide) (by decide)]
      norm_num [s,QuadrilateralThree.Threshold.real] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.support
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 3 (by decide) (by decide) (by decide) hABC
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .opposite 0 2 3 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 1 (by decide) (by decide) (by decide) hABH
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .opposite 0 2 1 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 0 1 9 (by decide) (by decide) (by decide) hAHS
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .opposite 0 1 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 3 5 (by decide) (by decide) (by decide) hBCF
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .opposite 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 3 7 (by decide) (by decide) (by decide) hBCQ
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .opposite 2 3 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 5 1 9 (by decide) (by decide) (by decide) p.outer
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .opposite 5 1 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.2
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.left_costs.2.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.left_costs.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.left_costs.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.q_costs.2.2.2
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.q_costs.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.q_costs.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := huQ
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := huS
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryAC (p : Setting a h b c e f X .top)
    (hOrder : b*h ≤ a*c)
    : False := by
  have hbox := p.top_box
  have hs := topProvedSigns_hold p
  have hPentagon := convex_of_pentagon_tests
    (show OrientHolds true (Bracket.eval W (6,3,7)) from Bracket.read_sound hs (by decide +kernel))
    (show OrientHolds true (Bracket.eval W (6,3,4)) from Bracket.read_sound hs (by decide +kernel))
    (show OrientHolds true (Bracket.eval W (6,3,1)) from Bracket.read_sound hs (by decide +kernel))
    (show OrientHolds true (Bracket.eval W (6,7,4)) from Bracket.read_sound hs (by decide +kernel))
    (show OrientHolds true (Bracket.eval W (6,7,1)) from Bracket.read_sound hs (by decide +kernel))
    (show OrientHolds true (Bracket.eval W (6,4,1)) from Bracket.read_sound hs (by decide +kernel))
    (show OrientHolds true (Bracket.eval W (3,7,4)) from Bracket.read_sound hs (by decide +kernel))
    (show OrientHolds true (Bracket.eval W (3,7,1)) from Bracket.read_sound hs (by decide +kernel))
    (show OrientHolds true (Bracket.eval W (3,4,1)) from Bracket.read_sound hs (by decide +kernel))
    (show OrientHolds true (Bracket.eval W (7,4,1)) from Bracket.read_sound hs (by decide +kernel))
  have huQ := p.above_sum p.lower_floor 1 (show OrientHolds true (Bracket.eval W (1,3,7)) from Bracket.read_sound hs (by decide +kernel))
  have huS := p.above_sum p.lower_floor 3 (show OrientHolds true (Bracket.eval W (1,3,9)) from Bracket.read_sound hs (by decide +kernel))
  apply rowAC_false (unitCoordinates .top (physical a h b c e f X)) (unitCoordinates_mem hbox)
  simp only [factorsAC,List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.side_area
      change 3*(93/1000) ≤ sarea (V 4) (V 3) (V 7) at hf
      rw [sarea_swap₁₂] at hf
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 3 4 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.pentagon 6 3 7 4 1 (by decide) hPentagon
      simp only [pentagonFactor,eval_minus,eval_times,eval_k]
      rw [eval_det_at .top 6 4 1 (by decide) (by decide) (by decide),eval_det_at .top 6 3 1 (by decide) (by decide) (by decide),eval_det_at .top 6 3 4 (by decide) (by decide) (by decide)]
      norm_num [s]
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
  · exact boxFactor_nonneg hbox 21 (by decide)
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
      have hf := hOrder
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 1 (by decide) (by decide) (by decide) (show OrientHolds true (Bracket.eval W (0,2,1)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 0 2 1 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 6 (by decide) (by decide) (by decide) (show OrientHolds true (Bracket.eval W (0,2,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 0 2 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 4 1 (by decide) (by decide) (by decide) (show OrientHolds true (Bracket.eval W (0,4,1)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 0 4 1 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 4 9 (by decide) (by decide) (by decide) (show OrientHolds true (Bracket.eval W (0,4,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 0 4 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 5 1 (by decide) (by decide) (by decide) (show OrientHolds true (Bracket.eval W (0,5,1)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 0 5 1 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 3 5 (by decide) (by decide) (by decide) (show OrientHolds true (Bracket.eval W (2,3,5)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 3 7 (by decide) (by decide) (by decide) (show OrientHolds true (Bracket.eval W (2,3,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 2 3 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 4 9 (by decide) (by decide) (by decide) (show OrientHolds true (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 3 4 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 1 6 (by decide) (by decide) (by decide) (show OrientHolds true (Bracket.eval W (3,1,6)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 3 1 6 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 4 5 1 (by decide) (by decide) (by decide) (show OrientHolds true (Bracket.eval W (4,5,1)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 4 5 1 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 4 5 9 (by decide) (by decide) (by decide) (show OrientHolds false (Bracket.eval W (4,5,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 4 5 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 4 1 9 (by decide) (by decide) (by decide) (show OrientHolds false (Bracket.eval W (4,1,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 4 1 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 1 9 (by decide) (by decide) (by decide) (show OrientHolds true (Bracket.eval W (5,1,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 5 1 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.top_costs.2.2.2.2
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.lower_floor
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.2
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.q_costs.2.2.2
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.q_costs.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.r_costs.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.q_costs.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.top_costs.2.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.top_costs.2.2.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.top_costs.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.top_costs.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := huQ
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := huS
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

theorem geometryBH (p : Setting a h b c e f X .top)
    (hOrder : a*c ≤ b*h)
    : False := by
  have hbox := p.top_box
  have hs := topProvedSigns_hold p
  have hPentagon := convex_of_pentagon_tests
    (show OrientHolds true (Bracket.eval W (6,3,7)) from Bracket.read_sound hs (by decide +kernel))
    (show OrientHolds true (Bracket.eval W (6,3,4)) from Bracket.read_sound hs (by decide +kernel))
    (show OrientHolds true (Bracket.eval W (6,3,1)) from Bracket.read_sound hs (by decide +kernel))
    (show OrientHolds true (Bracket.eval W (6,7,4)) from Bracket.read_sound hs (by decide +kernel))
    (show OrientHolds true (Bracket.eval W (6,7,1)) from Bracket.read_sound hs (by decide +kernel))
    (show OrientHolds true (Bracket.eval W (6,4,1)) from Bracket.read_sound hs (by decide +kernel))
    (show OrientHolds true (Bracket.eval W (3,7,4)) from Bracket.read_sound hs (by decide +kernel))
    (show OrientHolds true (Bracket.eval W (3,7,1)) from Bracket.read_sound hs (by decide +kernel))
    (show OrientHolds true (Bracket.eval W (3,4,1)) from Bracket.read_sound hs (by decide +kernel))
    (show OrientHolds true (Bracket.eval W (7,4,1)) from Bracket.read_sound hs (by decide +kernel))
  have huQ := p.above_sum p.lower_floor 1 (show OrientHolds true (Bracket.eval W (1,3,7)) from Bracket.read_sound hs (by decide +kernel))
  have huR := p.above_sum p.lower_floor 2 (show OrientHolds true (Bracket.eval W (1,3,8)) from Bracket.read_sound hs (by decide +kernel))
  apply rowBH_false (unitCoordinates .top (physical a h b c e f X)) (unitCoordinates_mem hbox)
  simp only [factorsBH,List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have ht := p.central.2
      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance
        0 3 1 6 (by decide) ⟨ht.2.1,ht.2.2,ht.1⟩
      norm_num [QuadrilateralThree.Threshold.real] at hf
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 0 3 1 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.side_area
      change 3*(93/1000) ≤ sarea (V 4) (V 3) (V 7) at hf
      rw [sarea_swap₁₂] at hf
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 3 4 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.central_bh hOrder
      norm_num [physical,s] at hf ⊢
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
  · exact boxFactor_nonneg hbox 17 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 18 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact boxFactor_nonneg hbox 21 (by decide)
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
      have hf := hOrder
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.support
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 3 (by decide) (by decide) (by decide) (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 0 2 3 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 0 2 1 (by decide) (by decide) (by decide) (show OrientHolds true (Bracket.eval W (0,2,1)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 0 2 1 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 3 7 (by decide) (by decide) (by decide) (show OrientHolds true (Bracket.eval W (2,3,7)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 2 3 7 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 2 4 9 (by decide) (by decide) (by decide) (show OrientHolds true (Bracket.eval W (2,4,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 2 4 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 3 4 9 (by decide) (by decide) (by decide) (show OrientHolds true (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 3 4 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 4 5 1 (by decide) (by decide) (by decide) (show OrientHolds true (Bracket.eval W (4,5,1)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 4 5 1 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_le 4 5 9 (by decide) (by decide) (by decide) (show OrientHolds false (Bracket.eval W (4,5,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 4 5 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.area_ge 5 1 9 (by decide) (by decide) (by decide) (show OrientHolds true (Bracket.eval W (5,1,9)) from Bracket.read_sound hs (by decide +kernel))
      simp only [triangleFactor,eval_minus,eval_signed,eval_k]
      rw [eval_det_at .top 5 1 9 (by decide) (by decide) (by decide)]
      norm_num [s]
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.lower_floor
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.2
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.anchors.2.2.2.2.2.2.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.q_costs.2.2.2
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.q_costs.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.q_costs.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.r_costs.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.top_costs.2.2.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := p.top_costs.1
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := huQ
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  refine ⟨?_, ?_⟩
  · exact by
      have hf := huR
      norm_num [physical,s] at hf ⊢
      linarith only [hf]
  exact List.forall_mem_nil _

end

end Heilbronn.Ten.SixBoundary.SidePairCases
