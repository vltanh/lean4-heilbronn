module

public import Heilbronn.Ten.Hulls.QuadrilateralThree.Tables
public import Heilbronn.Ten.Hulls.QuadrilateralThree.Spread

/-! Geometric verification of the nine printed quadrilateral capacity rows. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.QuadrilateralThree

open Cert.Expr
open Heilbronn.Nine.CornerFamilies (MeshLabelled mesh_ccw)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem rowS_geometry {z : ℕ → ℝ}
    (h : Placement .same z)
    (hm : MeshLabelled (config .same z 0) (config .same z 2) (config .same z 3) (config .same z 4) (config .same z 5) (config .same z 6))
    : False := by
  let V := config .same z
  obtain ⟨-, -, detACD, detBCD⟩ := hull_determinants (p := .same) (z := z)
  have hp : 0 < sarea (V 0) (V 2) (V 3) := by linarith only [detACD, h.b_lt_one]
  obtain ⟨-, -, -, mesh4, mesh5, mesh6, mesh7, mesh8, mesh9, mesh10, mesh11, mesh12, mesh13⟩ := mesh_ccw hp hm
  have hBCD : 0 < sarea (V 1) (V 2) (V 3) := by linarith only [detBCD, h.a_lt_one]
  have hABP : 0 < sarea (V 0) (V 1) (V 4) := h.P_in.1
  have hCDP : 0 < sarea (V 2) (V 3) (V 4) := h.P_in.2.2.1
  have hBDP : sarea (V 1) (V 3) (V 4) < 0 := by rw [diag_BD]; change -z 2 < 0; linarith only [h.magnitude_pos 2 (by decide) (by decide)]
  have hABQ : 0 < sarea (V 0) (V 1) (V 5) := h.Q_in.1
  have hADQ : sarea (V 0) (V 3) (V 5) < 0 := by
    have h := (h.Q_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 5))
    rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring] at h
    linarith only [h]
  have hABR : 0 < sarea (V 0) (V 1) (V 6) := h.R_in.1
  have hBCR : 0 < sarea (V 1) (V 2) (V 6) := h.R_in.2.1
  have hCDR : 0 < sarea (V 2) (V 3) (V 6) := h.R_in.2.2.1
  have hACR : 0 < sarea (V 0) (V 2) (V 6) := by rw [diag_AC]; change 0 < z 7; linarith only [h.magnitude_pos 7 (by decide) (by decide)]
  have hBDR : sarea (V 1) (V 3) (V 6) < 0 := by rw [diag_BD]; change -z 6 < 0; linarith only [h.magnitude_pos 6 (by decide) (by decide)]
  have hAQR : sarea (V 0) (V 5) (V 6) < 0 := by
    have h := (mesh4 : 0 < sarea (V 0) (V 6) (V 5))
    rw [show sarea (V 0) (V 6) (V 5) = -sarea (V 0) (V 5) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hCPR : 0 < sarea (V 2) (V 4) (V 6) := mesh5
  have hDPQ : sarea (V 3) (V 4) (V 5) < 0 := by
    have h := (mesh6 : 0 < sarea (V 3) (V 5) (V 4))
    rw [show sarea (V 3) (V 5) (V 4) = -sarea (V 3) (V 4) (V 5) by unfold sarea; ring] at h
    linarith only [h]
  have hPQR : 0 < sarea (V 4) (V 5) (V 6) := by
    have h := (mesh7 : 0 < sarea (V 6) (V 4) (V 5))
    rw [show sarea (V 6) (V 4) (V 5) = sarea (V 4) (V 5) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hAPR : sarea (V 0) (V 4) (V 6) < 0 := by
    have h := (mesh8 : 0 < sarea (V 0) (V 6) (V 4))
    rw [show sarea (V 0) (V 6) (V 4) = -sarea (V 0) (V 4) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hCPQ : 0 < sarea (V 2) (V 4) (V 5) := mesh9
  have hDQR : 0 < sarea (V 3) (V 5) (V 6) := mesh10
  have hAPQ : 0 < sarea (V 0) (V 4) (V 5) := mesh11
  have hCQR : 0 < sarea (V 2) (V 5) (V 6) := mesh12
  have hDPR : sarea (V 3) (V 4) (V 6) < 0 := by
    have h := (mesh13 : 0 < sarea (V 3) (V 6) (V 4))
    rw [show sarea (V 3) (V 6) (V 4) = -sarea (V 3) (V 4) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have inferredBQR : 0 < sarea (V 1) (V 6) (V 5) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 1)) (M := (V 6))
      ⟨(by rw [show sarea (V 0) (V 6) (V 5) = -sarea (V 0) (V 5) (V 6) by unfold sarea; ring]; linarith only [hAQR]), (by rw [show sarea (V 6) (V 3) (V 5) = sarea (V 3) (V 5) (V 6) by unfold sarea; ring]; linarith only [hDQR]), (by rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring]; linarith only [hADQ])⟩
      (show 0 ≤ sarea (V 1) (V 6) (V 0) from (show 0 < sarea (V 1) (V 6) (V 0) from (by rw [show sarea (V 1) (V 6) (V 0) = sarea (V 0) (V 1) (V 6) by unfold sarea; ring]; linarith only [hABR])).le)
      (by rw [sarea_self₂₃])
      (show 0 ≤ sarea (V 1) (V 6) (V 3) from (show 0 < sarea (V 1) (V 6) (V 3) from (by rw [show sarea (V 1) (V 6) (V 3) = -sarea (V 1) (V 3) (V 6) by unfold sarea; ring]; linarith only [hBDR])).le)) (clearance_ne h.clearance 1 6 5 (by decide) (by decide) (by decide)).symm
  have hBQR : sarea (V 1) (V 5) (V 6) < 0 := by
    have h := (inferredBQR : 0 < sarea (V 1) (V 6) (V 5))
    rw [show sarea (V 1) (V 6) (V 5) = -sarea (V 1) (V 5) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  apply rowS_false (unitCoordinates .same z) (unitCoordinates_mem h.box)
  simp only [factorsS, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 1 5 (by decide) (by decide) (by decide) true hABQ
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 1 6 (by decide) (by decide) (by decide) true hABR
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 4 5 (by decide) (by decide) (by decide) true hAPQ
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 4 6 (by decide) (by decide) (by decide) false (neg_pos.mpr hAPR)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 1 2 3 (by decide) (by decide) (by decide) true hBCD
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 1 2 6 (by decide) (by decide) (by decide) true hBCR
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 3 4 (by decide) (by decide) (by decide) true hCDP
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 3 6 (by decide) (by decide) (by decide) true hCDR
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 4 5 (by decide) (by decide) (by decide) true hCPQ
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 5 6 (by decide) (by decide) (by decide) true hCQR
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_quad_cost h.clearance 0 1 2 4 6 (by decide) ⟨hABR, hBCR, hCPR, (by rw [show sarea (V 4) (V 0) (V 6) = -sarea (V 0) (V 4) (V 6) by unfold sarea; ring]; linarith only [hAPR])⟩
      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .same z 0 1 2 (by decide) (by decide) (by decide), eval_tri_at .same z 0 2 4 (by decide) (by decide) (by decide)]
      norm_num [σ]
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_quad_cost h.clearance 0 1 2 5 6 (by decide) ⟨hABR, hBCR, hCQR, (by rw [show sarea (V 5) (V 0) (V 6) = -sarea (V 0) (V 5) (V 6) by unfold sarea; ring]; linarith only [hAQR])⟩
      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .same z 0 1 2 (by decide) (by decide) (by decide), eval_tri_at .same z 0 2 5 (by decide) (by decide) (by decide)]
      norm_num [σ]
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_quad_cost h.clearance 0 1 6 3 5 (by decide) ⟨hABQ, (by rw [show sarea (V 1) (V 6) (V 5) = -sarea (V 1) (V 5) (V 6) by unfold sarea; ring]; linarith only [hBQR]), (by rw [show sarea (V 6) (V 3) (V 5) = sarea (V 3) (V 5) (V 6) by unfold sarea; ring]; linarith only [hDQR]), (by rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring]; linarith only [hADQ])⟩
      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .same z 0 1 6 (by decide) (by decide) (by decide), eval_tri_at .same z 0 6 3 (by decide) (by decide) (by decide)]
      norm_num [σ]
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_quad_cost h.clearance 0 2 4 5 6 (by decide) ⟨hACR, hCPR, hPQR, (by rw [show sarea (V 5) (V 0) (V 6) = -sarea (V 0) (V 5) (V 6) by unfold sarea; ring]; linarith only [hAQR])⟩
      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .same z 0 2 4 (by decide) (by decide) (by decide), eval_tri_at .same z 0 4 5 (by decide) (by decide) (by decide)]
      norm_num [σ]
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 0 2 4 6 (by decide) ⟨hACR, hCPR, (by rw [show sarea (V 4) (V 0) (V 6) = -sarea (V 0) (V 4) (V 6) by unfold sarea; ring]; linarith only [hAPR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .same z 0 2 4 (by decide) (by decide) (by decide)]
      norm_num [σ, K]
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 0 2 5 6 (by decide) ⟨hACR, hCQR, (by rw [show sarea (V 5) (V 0) (V 6) = -sarea (V 0) (V 5) (V 6) by unfold sarea; ring]; linarith only [hAQR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .same z 0 2 5 (by decide) (by decide) (by decide)]
      norm_num [σ, K]
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 0 6 3 5 (by decide) ⟨(by rw [show sarea (V 0) (V 6) (V 5) = -sarea (V 0) (V 5) (V 6) by unfold sarea; ring]; linarith only [hAQR]), (by rw [show sarea (V 6) (V 3) (V 5) = sarea (V 3) (V 5) (V 6) by unfold sarea; ring]; linarith only [hDQR]), (by rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring]; linarith only [hADQ])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, Bool.false_eq_true, ite_false]
      rw [eval_tri_at .same z 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [σ, K]
      rw [sarea_swap₂₃ (V 0) (V 3) (V 6)] at hcap
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_quad_cost h.clearance 0 6 4 3 5 (by decide) ⟨(by rw [show sarea (V 0) (V 6) (V 5) = -sarea (V 0) (V 5) (V 6) by unfold sarea; ring]; linarith only [hAQR]), (by rw [show sarea (V 6) (V 4) (V 5) = sarea (V 4) (V 5) (V 6) by unfold sarea; ring]; linarith only [hPQR]), (by rw [show sarea (V 4) (V 3) (V 5) = -sarea (V 3) (V 4) (V 5) by unfold sarea; ring]; linarith only [hDPQ]), (by rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring]; linarith only [hADQ])⟩
      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .same z 0 6 4 (by decide) (by decide) (by decide), eval_tri_at .same z 0 4 3 (by decide) (by decide) (by decide)]
      norm_num [σ]
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_quad_cost h.clearance 1 2 4 5 6 (by decide) ⟨hBCR, hCPR, hPQR, (by rw [show sarea (V 5) (V 1) (V 6) = -sarea (V 1) (V 5) (V 6) by unfold sarea; ring]; linarith only [hBQR])⟩
      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .same z 1 2 4 (by decide) (by decide) (by decide), eval_tri_at .same z 1 4 5 (by decide) (by decide) (by decide)]
      norm_num [σ]
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_quad_cost h.clearance 2 3 5 6 4 (by decide) ⟨hCDP, (by rw [show sarea (V 3) (V 5) (V 4) = -sarea (V 3) (V 4) (V 5) by unfold sarea; ring]; linarith only [hDPQ]), (by rw [show sarea (V 5) (V 6) (V 4) = sarea (V 4) (V 5) (V 6) by unfold sarea; ring]; linarith only [hPQR]), (by rw [show sarea (V 6) (V 2) (V 4) = sarea (V 2) (V 4) (V 6) by unfold sarea; ring]; linarith only [hCPR])⟩
      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .same z 2 3 5 (by decide) (by decide) (by decide), eval_tri_at .same z 2 5 6 (by decide) (by decide) (by decide)]
      norm_num [σ]
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 2 3 5 4 (by decide) ⟨hCDP, (by rw [show sarea (V 3) (V 5) (V 4) = -sarea (V 3) (V 4) (V 5) by unfold sarea; ring]; linarith only [hDPQ]), (by rw [show sarea (V 5) (V 2) (V 4) = sarea (V 2) (V 4) (V 5) by unfold sarea; ring]; linarith only [hCPQ])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .same z 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [σ, K]
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 2 3 6 4 (by decide) ⟨hCDP, (by rw [show sarea (V 3) (V 6) (V 4) = -sarea (V 3) (V 4) (V 6) by unfold sarea; ring]; linarith only [hDPR]), (by rw [show sarea (V 6) (V 2) (V 4) = sarea (V 2) (V 4) (V 6) by unfold sarea; ring]; linarith only [hCPR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .same z 2 3 6 (by decide) (by decide) (by decide)]
      norm_num [σ, K]
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 3 4 5 (by decide) (by decide) (by decide) false (neg_pos.mpr hDPQ)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 3 5 6 (by decide) (by decide) (by decide) true hDQR
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 1 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 10 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 13 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 3 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 4 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 5 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 8 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 9 (by decide)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 4 5 6 (by decide) (by decide) (by decide) true hPQR
  exact List.forall_mem_nil _

theorem rowA1_geometry {z : ℕ → ℝ}
    (h : Placement .adjacent z)
    (hm : MeshLabelled (config .adjacent z 0) (config .adjacent z 2) (config .adjacent z 3) (config .adjacent z 6) (config .adjacent z 4) (config .adjacent z 5))
    : False := by
  let V := config .adjacent z
  obtain ⟨-, -, detACD, -⟩ := hull_determinants (p := .adjacent) (z := z)
  have hp : 0 < sarea (V 0) (V 2) (V 3) := by linarith only [detACD, h.b_lt_one]
  obtain ⟨-, -, -, mesh4, mesh5, mesh6, -, -, mesh9, mesh10, mesh11, -, -⟩ := mesh_ccw hp hm
  have hBCP : 0 < sarea (V 1) (V 2) (V 4) := h.P_in.2.1
  have hCDP : 0 < sarea (V 2) (V 3) (V 4) := h.P_in.2.2.1
  have hADP : sarea (V 0) (V 3) (V 4) < 0 := by
    have h := (h.P_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 4))
    rw [show sarea (V 3) (V 0) (V 4) = -sarea (V 0) (V 3) (V 4) by unfold sarea; ring] at h
    linarith only [h]
  have hBDP : sarea (V 1) (V 3) (V 4) < 0 := by rw [diag_BD]; change -z 2 < 0; linarith only [h.magnitude_pos 2 (by decide) (by decide)]
  have hABQ : 0 < sarea (V 0) (V 1) (V 5) := h.Q_in.1
  have hBCQ : 0 < sarea (V 1) (V 2) (V 5) := h.Q_in.2.1
  have hCDQ : 0 < sarea (V 2) (V 3) (V 5) := h.Q_in.2.2.1
  have hBDQ : sarea (V 1) (V 3) (V 5) < 0 := by rw [diag_BD]; change -z 4 < 0; linarith only [h.magnitude_pos 4 (by decide) (by decide)]
  have hBCR : 0 < sarea (V 1) (V 2) (V 6) := h.R_in.2.1
  have hBDR : 0 < sarea (V 1) (V 3) (V 6) := by rw [diag_BD]; change 0 < -(-z 6); linarith only [h.magnitude_pos 6 (by decide) (by decide)]
  have hAPQ : sarea (V 0) (V 4) (V 5) < 0 := by
    have h := (mesh4 : 0 < sarea (V 0) (V 5) (V 4))
    rw [show sarea (V 0) (V 5) (V 4) = -sarea (V 0) (V 4) (V 5) by unfold sarea; ring] at h
    linarith only [h]
  have hCQR : sarea (V 2) (V 5) (V 6) < 0 := by
    have h := (mesh5 : 0 < sarea (V 2) (V 6) (V 5))
    rw [show sarea (V 2) (V 6) (V 5) = -sarea (V 2) (V 5) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hDPR : 0 < sarea (V 3) (V 4) (V 6) := mesh6
  have hCPR : sarea (V 2) (V 4) (V 6) < 0 := by
    have h := (mesh9 : 0 < sarea (V 2) (V 6) (V 4))
    rw [show sarea (V 2) (V 6) (V 4) = -sarea (V 2) (V 4) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hDPQ : 0 < sarea (V 3) (V 4) (V 5) := mesh10
  have hAPR : sarea (V 0) (V 4) (V 6) < 0 := by
    have h := (mesh11 : 0 < sarea (V 0) (V 6) (V 4))
    rw [show sarea (V 0) (V 6) (V 4) = -sarea (V 0) (V 4) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have inferredBPR : 0 < sarea (V 6) (V 1) (V 4) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 6)) (M := (V 1))
      ⟨hBCP, hCDP, (by rw [show sarea (V 3) (V 1) (V 4) = -sarea (V 1) (V 3) (V 4) by unfold sarea; ring]; linarith only [hBDP])⟩
      (by rw [sarea_self₂₃])
      (show 0 ≤ sarea (V 6) (V 1) (V 2) from (show 0 < sarea (V 6) (V 1) (V 2) from (by rw [show sarea (V 6) (V 1) (V 2) = sarea (V 1) (V 2) (V 6) by unfold sarea; ring]; linarith only [hBCR])).le)
      (show 0 ≤ sarea (V 6) (V 1) (V 3) from (show 0 < sarea (V 6) (V 1) (V 3) from (by rw [show sarea (V 6) (V 1) (V 3) = sarea (V 1) (V 3) (V 6) by unfold sarea; ring]; linarith only [hBDR])).le)) (clearance_ne h.clearance 6 1 4 (by decide) (by decide) (by decide)).symm
  have hBPR : 0 < sarea (V 1) (V 4) (V 6) := by
    have h := (inferredBPR : 0 < sarea (V 6) (V 1) (V 4))
    rw [show sarea (V 6) (V 1) (V 4) = sarea (V 1) (V 4) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have inferredBQR : 0 < sarea (V 6) (V 1) (V 5) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 6)) (M := (V 1))
      ⟨hBCQ, hCDQ, (by rw [show sarea (V 3) (V 1) (V 5) = -sarea (V 1) (V 3) (V 5) by unfold sarea; ring]; linarith only [hBDQ])⟩
      (by rw [sarea_self₂₃])
      (show 0 ≤ sarea (V 6) (V 1) (V 2) from (show 0 < sarea (V 6) (V 1) (V 2) from (by rw [show sarea (V 6) (V 1) (V 2) = sarea (V 1) (V 2) (V 6) by unfold sarea; ring]; linarith only [hBCR])).le)
      (show 0 ≤ sarea (V 6) (V 1) (V 3) from (show 0 < sarea (V 6) (V 1) (V 3) from (by rw [show sarea (V 6) (V 1) (V 3) = sarea (V 1) (V 3) (V 6) by unfold sarea; ring]; linarith only [hBDR])).le)) (clearance_ne h.clearance 6 1 5 (by decide) (by decide) (by decide)).symm
  have hBQR : 0 < sarea (V 1) (V 5) (V 6) := by
    have h := (inferredBQR : 0 < sarea (V 6) (V 1) (V 5))
    rw [show sarea (V 6) (V 1) (V 5) = sarea (V 1) (V 5) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  apply rowA1_false (unitCoordinates .adjacent z) (unitCoordinates_mem h.box)
  simp only [factorsA1, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 0 6 3 4 (by decide) ⟨(by rw [show sarea (V 0) (V 6) (V 4) = -sarea (V 0) (V 4) (V 6) by unfold sarea; ring]; linarith only [hAPR]), (by rw [show sarea (V 6) (V 3) (V 4) = sarea (V 3) (V 4) (V 6) by unfold sarea; ring]; linarith only [hDPR]), (by rw [show sarea (V 3) (V 0) (V 4) = -sarea (V 0) (V 3) (V 4) by unfold sarea; ring]; linarith only [hADP])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, Bool.false_eq_true, ite_false]
      rw [eval_tri_at .adjacent z 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [σ, K]
      rw [sarea_swap₂₃ (V 0) (V 3) (V 6)] at hcap
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := two_triangle_cost h.clearance 1 2 6 4 5 (by decide) ⟨hBCP, (by rw [show sarea (V 2) (V 6) (V 4) = -sarea (V 2) (V 4) (V 6) by unfold sarea; ring]; linarith only [hCPR]), (by rw [show sarea (V 6) (V 1) (V 4) = sarea (V 1) (V 4) (V 6) by unfold sarea; ring]; linarith only [hBPR])⟩ ⟨hBCQ, (by rw [show sarea (V 2) (V 6) (V 5) = -sarea (V 2) (V 5) (V 6) by unfold sarea; ring]; linarith only [hCQR]), (by rw [show sarea (V 6) (V 1) (V 5) = sarea (V 1) (V 5) (V 6) by unfold sarea; ring]; linarith only [hBQR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .adjacent z 1 2 6 (by decide) (by decide) (by decide)]
      norm_num [σ, K]
      linarith only [hcap]
  exact List.forall_mem_nil _

theorem rowA2_geometry {z : ℕ → ℝ}
    (h : Placement .adjacent z)
    (hm : MeshLabelled (config .adjacent z 0) (config .adjacent z 2) (config .adjacent z 3) (config .adjacent z 4) (config .adjacent z 6) (config .adjacent z 5))
    : False := by
  let V := config .adjacent z
  obtain ⟨-, -, detACD, -⟩ := hull_determinants (p := .adjacent) (z := z)
  have hp : 0 < sarea (V 0) (V 2) (V 3) := by linarith only [detACD, h.b_lt_one]
  obtain ⟨-, -, -, mesh4, -, mesh6, -, -, mesh9, -, -, mesh12, -⟩ := mesh_ccw hp hm
  have hACD : 0 < sarea (V 0) (V 2) (V 3) := by linarith only [detACD, h.b_lt_one]
  have hBCP : 0 < sarea (V 1) (V 2) (V 4) := h.P_in.2.1
  have hCDP : 0 < sarea (V 2) (V 3) (V 4) := h.P_in.2.2.1
  have hBDP : sarea (V 1) (V 3) (V 4) < 0 := by rw [diag_BD]; change -z 2 < 0; linarith only [h.magnitude_pos 2 (by decide) (by decide)]
  have hABQ : 0 < sarea (V 0) (V 1) (V 5) := h.Q_in.1
  have hBCQ : 0 < sarea (V 1) (V 2) (V 5) := h.Q_in.2.1
  have hCDQ : 0 < sarea (V 2) (V 3) (V 5) := h.Q_in.2.2.1
  have hACQ : 0 < sarea (V 0) (V 2) (V 5) := by rw [diag_AC]; change 0 < z 5; linarith only [h.magnitude_pos 5 (by decide) (by decide)]
  have hBDQ : sarea (V 1) (V 3) (V 5) < 0 := by rw [diag_BD]; change -z 4 < 0; linarith only [h.magnitude_pos 4 (by decide) (by decide)]
  have hBCR : 0 < sarea (V 1) (V 2) (V 6) := h.R_in.2.1
  have hADR : sarea (V 0) (V 3) (V 6) < 0 := by
    have h := (h.R_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 6))
    rw [show sarea (V 3) (V 0) (V 6) = -sarea (V 0) (V 3) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hBDR : 0 < sarea (V 1) (V 3) (V 6) := by rw [diag_BD]; change 0 < -(-z 6); linarith only [h.magnitude_pos 6 (by decide) (by decide)]
  have hAQR : 0 < sarea (V 0) (V 5) (V 6) := mesh4
  have hDPR : sarea (V 3) (V 4) (V 6) < 0 := by
    have h := (mesh6 : 0 < sarea (V 3) (V 6) (V 4))
    rw [show sarea (V 3) (V 6) (V 4) = -sarea (V 3) (V 4) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hCPR : 0 < sarea (V 2) (V 4) (V 6) := mesh9
  have hCQR : sarea (V 2) (V 5) (V 6) < 0 := by
    have h := (mesh12 : 0 < sarea (V 2) (V 6) (V 5))
    rw [show sarea (V 2) (V 6) (V 5) = -sarea (V 2) (V 5) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have inferredBQR : 0 < sarea (V 6) (V 1) (V 5) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 6)) (M := (V 1))
      ⟨hBCQ, hCDQ, (by rw [show sarea (V 3) (V 1) (V 5) = -sarea (V 1) (V 3) (V 5) by unfold sarea; ring]; linarith only [hBDQ])⟩
      (by rw [sarea_self₂₃])
      (show 0 ≤ sarea (V 6) (V 1) (V 2) from (show 0 < sarea (V 6) (V 1) (V 2) from (by rw [show sarea (V 6) (V 1) (V 2) = sarea (V 1) (V 2) (V 6) by unfold sarea; ring]; linarith only [hBCR])).le)
      (show 0 ≤ sarea (V 6) (V 1) (V 3) from (show 0 < sarea (V 6) (V 1) (V 3) from (by rw [show sarea (V 6) (V 1) (V 3) = sarea (V 1) (V 3) (V 6) by unfold sarea; ring]; linarith only [hBDR])).le)) (clearance_ne h.clearance 6 1 5 (by decide) (by decide) (by decide)).symm
  have hBQR : 0 < sarea (V 1) (V 5) (V 6) := by
    have h := (inferredBQR : 0 < sarea (V 6) (V 1) (V 5))
    rw [show sarea (V 6) (V 1) (V 5) = sarea (V 1) (V 5) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  apply rowA2_false (unitCoordinates .adjacent z) (unitCoordinates_mem h.box)
  simp only [factorsA2, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 1 5 (by decide) (by decide) (by decide) true hABQ
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 2 3 (by decide) (by decide) (by decide) true hACD
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 3 6 (by decide) (by decide) (by decide) false (neg_pos.mpr hADR)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 1 5 6 (by decide) (by decide) (by decide) true hBQR
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 5 6 (by decide) (by decide) (by decide) false (neg_pos.mpr hCQR)
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 0 2 6 5 (by decide) ⟨hACQ, (by rw [show sarea (V 2) (V 6) (V 5) = -sarea (V 2) (V 5) (V 6) by unfold sarea; ring]; linarith only [hCQR]), (by rw [show sarea (V 6) (V 0) (V 5) = sarea (V 0) (V 5) (V 6) by unfold sarea; ring]; linarith only [hAQR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .adjacent z 0 2 6 (by decide) (by decide) (by decide)]
      norm_num [σ, K]
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 2 3 6 4 (by decide) ⟨hCDP, (by rw [show sarea (V 3) (V 6) (V 4) = -sarea (V 3) (V 4) (V 6) by unfold sarea; ring]; linarith only [hDPR]), (by rw [show sarea (V 6) (V 2) (V 4) = sarea (V 2) (V 4) (V 6) by unfold sarea; ring]; linarith only [hCPR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .adjacent z 2 3 6 (by decide) (by decide) (by decide)]
      norm_num [σ, K]
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 1 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 10 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 13 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 3 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 8 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 9 (by decide)
  exact List.forall_mem_nil _

theorem rowA3_geometry {z : ℕ → ℝ}
    (h : Placement .adjacent z)
    (hm : MeshLabelled (config .adjacent z 0) (config .adjacent z 2) (config .adjacent z 3) (config .adjacent z 4) (config .adjacent z 5) (config .adjacent z 6))
    : False := by
  let V := config .adjacent z
  obtain ⟨-, -, detACD, -⟩ := hull_determinants (p := .adjacent) (z := z)
  have hp : 0 < sarea (V 0) (V 2) (V 3) := by linarith only [detACD, h.b_lt_one]
  obtain ⟨-, -, -, mesh4, -, mesh6, -, -, -, mesh10, mesh11, -, -⟩ := mesh_ccw hp hm
  have hABP : 0 < sarea (V 0) (V 1) (V 4) := h.P_in.1
  have hBCP : 0 < sarea (V 1) (V 2) (V 4) := h.P_in.2.1
  have hCDP : 0 < sarea (V 2) (V 3) (V 4) := h.P_in.2.2.1
  have hBDP : sarea (V 1) (V 3) (V 4) < 0 := by rw [diag_BD]; change -z 2 < 0; linarith only [h.magnitude_pos 2 (by decide) (by decide)]
  have hBCQ : 0 < sarea (V 1) (V 2) (V 5) := h.Q_in.2.1
  have hCDQ : 0 < sarea (V 2) (V 3) (V 5) := h.Q_in.2.2.1
  have hADQ : sarea (V 0) (V 3) (V 5) < 0 := by
    have h := (h.Q_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 5))
    rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring] at h
    linarith only [h]
  have hBDQ : sarea (V 1) (V 3) (V 5) < 0 := by rw [diag_BD]; change -z 4 < 0; linarith only [h.magnitude_pos 4 (by decide) (by decide)]
  have hABR : 0 < sarea (V 0) (V 1) (V 6) := h.R_in.1
  have hBCR : 0 < sarea (V 1) (V 2) (V 6) := h.R_in.2.1
  have hBDR : 0 < sarea (V 1) (V 3) (V 6) := by rw [diag_BD]; change 0 < -(-z 6); linarith only [h.magnitude_pos 6 (by decide) (by decide)]
  have hAQR : sarea (V 0) (V 5) (V 6) < 0 := by
    have h := (mesh4 : 0 < sarea (V 0) (V 6) (V 5))
    rw [show sarea (V 0) (V 6) (V 5) = -sarea (V 0) (V 5) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hDPQ : sarea (V 3) (V 4) (V 5) < 0 := by
    have h := (mesh6 : 0 < sarea (V 3) (V 5) (V 4))
    rw [show sarea (V 3) (V 5) (V 4) = -sarea (V 3) (V 4) (V 5) by unfold sarea; ring] at h
    linarith only [h]
  have hDQR : 0 < sarea (V 3) (V 5) (V 6) := mesh10
  have hAPQ : 0 < sarea (V 0) (V 4) (V 5) := mesh11
  apply rowA3_false (unitCoordinates .adjacent z) (unitCoordinates_mem h.box)
  simp only [factorsA3, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 1 6 (by decide) (by decide) (by decide) true hABR
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 0 6 3 5 (by decide) ⟨(by rw [show sarea (V 0) (V 6) (V 5) = -sarea (V 0) (V 5) (V 6) by unfold sarea; ring]; linarith only [hAQR]), (by rw [show sarea (V 6) (V 3) (V 5) = sarea (V 3) (V 5) (V 6) by unfold sarea; ring]; linarith only [hDQR]), (by rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring]; linarith only [hADQ])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, Bool.false_eq_true, ite_false]
      rw [eval_tri_at .adjacent z 0 3 6 (by decide) (by decide) (by decide)]
      norm_num [σ, K]
      rw [sarea_swap₂₃ (V 0) (V 3) (V 6)] at hcap
      linarith only [hcap]
  exact List.forall_mem_nil _

theorem rowO_geometry {z : ℕ → ℝ}
    (h : Placement .opposite z)
    : False := by
  let V := config .opposite z
  have hBCP : 0 < sarea (V 1) (V 2) (V 4) := h.P_in.2.1
  have hCDP : 0 < sarea (V 2) (V 3) (V 4) := h.P_in.2.2.1
  have hADP : sarea (V 0) (V 3) (V 4) < 0 := by
    have h := (h.P_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 4))
    rw [show sarea (V 3) (V 0) (V 4) = -sarea (V 0) (V 3) (V 4) by unfold sarea; ring] at h
    linarith only [h]
  have hACP : 0 < sarea (V 0) (V 2) (V 4) := by rw [diag_AC]; change 0 < z 3; linarith only [h.magnitude_pos 3 (by decide) (by decide)]
  have hBDP : sarea (V 1) (V 3) (V 4) < 0 := by rw [diag_BD]; change -z 2 < 0; linarith only [h.magnitude_pos 2 (by decide) (by decide)]
  have hBCQ : 0 < sarea (V 1) (V 2) (V 5) := h.Q_in.2.1
  have hCDQ : 0 < sarea (V 2) (V 3) (V 5) := h.Q_in.2.2.1
  have hADQ : sarea (V 0) (V 3) (V 5) < 0 := by
    have h := (h.Q_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 5))
    rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring] at h
    linarith only [h]
  have hACQ : 0 < sarea (V 0) (V 2) (V 5) := by rw [diag_AC]; change 0 < z 5; linarith only [h.magnitude_pos 5 (by decide) (by decide)]
  have hBDQ : sarea (V 1) (V 3) (V 5) < 0 := by rw [diag_BD]; change -z 4 < 0; linarith only [h.magnitude_pos 4 (by decide) (by decide)]
  have hABR : 0 < sarea (V 0) (V 1) (V 6) := h.R_in.1
  have hBCR : 0 < sarea (V 1) (V 2) (V 6) := h.R_in.2.1
  have hCDR : 0 < sarea (V 2) (V 3) (V 6) := h.R_in.2.2.1
  have hADR : sarea (V 0) (V 3) (V 6) < 0 := by
    have h := (h.R_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 6))
    rw [show sarea (V 3) (V 0) (V 6) = -sarea (V 0) (V 3) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hACR : sarea (V 0) (V 2) (V 6) < 0 := by rw [diag_AC]; change -z 7 < 0; linarith only [h.magnitude_pos 7 (by decide) (by decide)]
  have hBDR : 0 < sarea (V 1) (V 3) (V 6) := by rw [diag_BD]; change 0 < -(-z 6); linarith only [h.magnitude_pos 6 (by decide) (by decide)]
  have inferredCPR : 0 < sarea (V 6) (V 2) (V 4) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 6)) (M := (V 2))
      ⟨hACP, hCDP, (by rw [show sarea (V 3) (V 0) (V 4) = -sarea (V 0) (V 3) (V 4) by unfold sarea; ring]; linarith only [hADP])⟩
      (show 0 ≤ sarea (V 6) (V 2) (V 0) from (show 0 < sarea (V 6) (V 2) (V 0) from (by rw [show sarea (V 6) (V 2) (V 0) = -sarea (V 0) (V 2) (V 6) by unfold sarea; ring]; linarith only [hACR])).le)
      (by rw [sarea_self₂₃])
      (show 0 ≤ sarea (V 6) (V 2) (V 3) from (show 0 < sarea (V 6) (V 2) (V 3) from (by rw [show sarea (V 6) (V 2) (V 3) = sarea (V 2) (V 3) (V 6) by unfold sarea; ring]; linarith only [hCDR])).le)) (clearance_ne h.clearance 6 2 4 (by decide) (by decide) (by decide)).symm
  have hCPR : 0 < sarea (V 2) (V 4) (V 6) := by
    have h := (inferredCPR : 0 < sarea (V 6) (V 2) (V 4))
    rw [show sarea (V 6) (V 2) (V 4) = sarea (V 2) (V 4) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have inferredCQR : 0 < sarea (V 6) (V 2) (V 5) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 6)) (M := (V 2))
      ⟨hACQ, hCDQ, (by rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring]; linarith only [hADQ])⟩
      (show 0 ≤ sarea (V 6) (V 2) (V 0) from (show 0 < sarea (V 6) (V 2) (V 0) from (by rw [show sarea (V 6) (V 2) (V 0) = -sarea (V 0) (V 2) (V 6) by unfold sarea; ring]; linarith only [hACR])).le)
      (by rw [sarea_self₂₃])
      (show 0 ≤ sarea (V 6) (V 2) (V 3) from (show 0 < sarea (V 6) (V 2) (V 3) from (by rw [show sarea (V 6) (V 2) (V 3) = sarea (V 2) (V 3) (V 6) by unfold sarea; ring]; linarith only [hCDR])).le)) (clearance_ne h.clearance 6 2 5 (by decide) (by decide) (by decide)).symm
  have hCQR : 0 < sarea (V 2) (V 5) (V 6) := by
    have h := (inferredCQR : 0 < sarea (V 6) (V 2) (V 5))
    rw [show sarea (V 6) (V 2) (V 5) = sarea (V 2) (V 5) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have inferredDPR : 0 < sarea (V 3) (V 6) (V 4) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 3)) (M := (V 6))
      ⟨hBCP, hCDP, (by rw [show sarea (V 3) (V 1) (V 4) = -sarea (V 1) (V 3) (V 4) by unfold sarea; ring]; linarith only [hBDP])⟩
      (show 0 ≤ sarea (V 3) (V 6) (V 1) from (show 0 < sarea (V 3) (V 6) (V 1) from (by rw [show sarea (V 3) (V 6) (V 1) = sarea (V 1) (V 3) (V 6) by unfold sarea; ring]; linarith only [hBDR])).le)
      (show 0 ≤ sarea (V 3) (V 6) (V 2) from (show 0 < sarea (V 3) (V 6) (V 2) from (by rw [show sarea (V 3) (V 6) (V 2) = sarea (V 2) (V 3) (V 6) by unfold sarea; ring]; linarith only [hCDR])).le)
      (by rw [sarea_self₁₃])) (clearance_ne h.clearance 3 6 4 (by decide) (by decide) (by decide)).symm
  have hDPR : sarea (V 3) (V 4) (V 6) < 0 := by
    have h := (inferredDPR : 0 < sarea (V 3) (V 6) (V 4))
    rw [show sarea (V 3) (V 6) (V 4) = -sarea (V 3) (V 4) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have inferredDQR : 0 < sarea (V 3) (V 6) (V 5) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 3)) (M := (V 6))
      ⟨hBCQ, hCDQ, (by rw [show sarea (V 3) (V 1) (V 5) = -sarea (V 1) (V 3) (V 5) by unfold sarea; ring]; linarith only [hBDQ])⟩
      (show 0 ≤ sarea (V 3) (V 6) (V 1) from (show 0 < sarea (V 3) (V 6) (V 1) from (by rw [show sarea (V 3) (V 6) (V 1) = sarea (V 1) (V 3) (V 6) by unfold sarea; ring]; linarith only [hBDR])).le)
      (show 0 ≤ sarea (V 3) (V 6) (V 2) from (show 0 < sarea (V 3) (V 6) (V 2) from (by rw [show sarea (V 3) (V 6) (V 2) = sarea (V 2) (V 3) (V 6) by unfold sarea; ring]; linarith only [hCDR])).le)
      (by rw [sarea_self₁₃])) (clearance_ne h.clearance 3 6 5 (by decide) (by decide) (by decide)).symm
  have hDQR : sarea (V 3) (V 5) (V 6) < 0 := by
    have h := (inferredDQR : 0 < sarea (V 3) (V 6) (V 5))
    rw [show sarea (V 3) (V 6) (V 5) = -sarea (V 3) (V 5) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  apply rowO_false (unitCoordinates .opposite z) (unitCoordinates_mem h.box)
  simp only [factorsO, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 1 6 (by decide) (by decide) (by decide) true hABR
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := two_triangle_cost h.clearance 2 3 6 4 5 (by decide) ⟨hCDP, (by rw [show sarea (V 3) (V 6) (V 4) = -sarea (V 3) (V 4) (V 6) by unfold sarea; ring]; linarith only [hDPR]), (by rw [show sarea (V 6) (V 2) (V 4) = sarea (V 2) (V 4) (V 6) by unfold sarea; ring]; linarith only [hCPR])⟩ ⟨hCDQ, (by rw [show sarea (V 3) (V 6) (V 5) = -sarea (V 3) (V 5) (V 6) by unfold sarea; ring]; linarith only [hDQR]), (by rw [show sarea (V 6) (V 2) (V 5) = sarea (V 2) (V 5) (V 6) by unfold sarea; ring]; linarith only [hCQR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .opposite z 2 3 6 (by decide) (by decide) (by decide)]
      norm_num [σ, K]
      linarith only [hcap]
  exact List.forall_mem_nil _

theorem rowT1_geometry {z : ℕ → ℝ}
    (h : Placement .three z)
    (givenAPQ : sarea (config .three z 0) (config .three z 4) (config .three z 5) < 0)
    : False := by
  let V := config .three z
  have hBCP : 0 < sarea (V 1) (V 2) (V 4) := h.P_in.2.1
  have hCDP : 0 < sarea (V 2) (V 3) (V 4) := h.P_in.2.2.1
  have hADP : sarea (V 0) (V 3) (V 4) < 0 := by
    have h := (h.P_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 4))
    rw [show sarea (V 3) (V 0) (V 4) = -sarea (V 0) (V 3) (V 4) by unfold sarea; ring] at h
    linarith only [h]
  have hACP : 0 < sarea (V 0) (V 2) (V 4) := by rw [diag_AC]; change 0 < z 3; linarith only [h.magnitude_pos 3 (by decide) (by decide)]
  have hBDP : sarea (V 1) (V 3) (V 4) < 0 := by rw [diag_BD]; change -z 2 < 0; linarith only [h.magnitude_pos 2 (by decide) (by decide)]
  have hABQ : 0 < sarea (V 0) (V 1) (V 5) := h.Q_in.1
  have hBCQ : 0 < sarea (V 1) (V 2) (V 5) := h.Q_in.2.1
  have hCDQ : 0 < sarea (V 2) (V 3) (V 5) := h.Q_in.2.2.1
  have hADQ : sarea (V 0) (V 3) (V 5) < 0 := by
    have h := (h.Q_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 5))
    rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring] at h
    linarith only [h]
  have hACQ : 0 < sarea (V 0) (V 2) (V 5) := by rw [diag_AC]; change 0 < z 5; linarith only [h.magnitude_pos 5 (by decide) (by decide)]
  have hBDQ : 0 < sarea (V 1) (V 3) (V 5) := by rw [diag_BD]; change 0 < -(-z 4); linarith only [h.magnitude_pos 4 (by decide) (by decide)]
  have hABR : 0 < sarea (V 0) (V 1) (V 6) := h.R_in.1
  have hBCR : 0 < sarea (V 1) (V 2) (V 6) := h.R_in.2.1
  have hCDR : 0 < sarea (V 2) (V 3) (V 6) := h.R_in.2.2.1
  have hADR : sarea (V 0) (V 3) (V 6) < 0 := by
    have h := (h.R_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 6))
    rw [show sarea (V 3) (V 0) (V 6) = -sarea (V 0) (V 3) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hACR : sarea (V 0) (V 2) (V 6) < 0 := by rw [diag_AC]; change -z 7 < 0; linarith only [h.magnitude_pos 7 (by decide) (by decide)]
  have hBDR : 0 < sarea (V 1) (V 3) (V 6) := by rw [diag_BD]; change 0 < -(-z 6); linarith only [h.magnitude_pos 6 (by decide) (by decide)]
  have hAPQ : sarea (V 0) (V 4) (V 5) < 0 := givenAPQ
  have inferredAPR : 0 < sarea (V 0) (V 6) (V 4) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 0)) (M := (V 6))
      ⟨hACP, hCDP, (by rw [show sarea (V 3) (V 0) (V 4) = -sarea (V 0) (V 3) (V 4) by unfold sarea; ring]; linarith only [hADP])⟩
      (by rw [sarea_self₁₃])
      (show 0 ≤ sarea (V 0) (V 6) (V 2) from (show 0 < sarea (V 0) (V 6) (V 2) from (by rw [show sarea (V 0) (V 6) (V 2) = -sarea (V 0) (V 2) (V 6) by unfold sarea; ring]; linarith only [hACR])).le)
      (show 0 ≤ sarea (V 0) (V 6) (V 3) from (show 0 < sarea (V 0) (V 6) (V 3) from (by rw [show sarea (V 0) (V 6) (V 3) = -sarea (V 0) (V 3) (V 6) by unfold sarea; ring]; linarith only [hADR])).le)) (clearance_ne h.clearance 0 6 4 (by decide) (by decide) (by decide)).symm
  have hAPR : sarea (V 0) (V 4) (V 6) < 0 := by
    have h := (inferredAPR : 0 < sarea (V 0) (V 6) (V 4))
    rw [show sarea (V 0) (V 6) (V 4) = -sarea (V 0) (V 4) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have inferredBPQ : 0 < sarea (V 5) (V 1) (V 4) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 5)) (M := (V 1))
      ⟨hBCP, hCDP, (by rw [show sarea (V 3) (V 1) (V 4) = -sarea (V 1) (V 3) (V 4) by unfold sarea; ring]; linarith only [hBDP])⟩
      (by rw [sarea_self₂₃])
      (show 0 ≤ sarea (V 5) (V 1) (V 2) from (show 0 < sarea (V 5) (V 1) (V 2) from (by rw [show sarea (V 5) (V 1) (V 2) = sarea (V 1) (V 2) (V 5) by unfold sarea; ring]; linarith only [hBCQ])).le)
      (show 0 ≤ sarea (V 5) (V 1) (V 3) from (show 0 < sarea (V 5) (V 1) (V 3) from (by rw [show sarea (V 5) (V 1) (V 3) = sarea (V 1) (V 3) (V 5) by unfold sarea; ring]; linarith only [hBDQ])).le)) (clearance_ne h.clearance 5 1 4 (by decide) (by decide) (by decide)).symm
  have hBPQ : 0 < sarea (V 1) (V 4) (V 5) := by
    have h := (inferredBPQ : 0 < sarea (V 5) (V 1) (V 4))
    rw [show sarea (V 5) (V 1) (V 4) = sarea (V 1) (V 4) (V 5) by unfold sarea; ring] at h
    linarith only [h]
  have inferredBPR : 0 < sarea (V 6) (V 1) (V 4) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 6)) (M := (V 1))
      ⟨hBCP, hCDP, (by rw [show sarea (V 3) (V 1) (V 4) = -sarea (V 1) (V 3) (V 4) by unfold sarea; ring]; linarith only [hBDP])⟩
      (by rw [sarea_self₂₃])
      (show 0 ≤ sarea (V 6) (V 1) (V 2) from (show 0 < sarea (V 6) (V 1) (V 2) from (by rw [show sarea (V 6) (V 1) (V 2) = sarea (V 1) (V 2) (V 6) by unfold sarea; ring]; linarith only [hBCR])).le)
      (show 0 ≤ sarea (V 6) (V 1) (V 3) from (show 0 < sarea (V 6) (V 1) (V 3) from (by rw [show sarea (V 6) (V 1) (V 3) = sarea (V 1) (V 3) (V 6) by unfold sarea; ring]; linarith only [hBDR])).le)) (clearance_ne h.clearance 6 1 4 (by decide) (by decide) (by decide)).symm
  have hBPR : 0 < sarea (V 1) (V 4) (V 6) := by
    have h := (inferredBPR : 0 < sarea (V 6) (V 1) (V 4))
    rw [show sarea (V 6) (V 1) (V 4) = sarea (V 1) (V 4) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  apply rowT1_false (unitCoordinates .three z) (unitCoordinates_mem h.box)
  simp only [factorsT1, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 3 4 (by decide) (by decide) (by decide) true hCDP
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := two_triangle_cost h.clearance 0 1 4 5 6 (by decide) ⟨hABQ, hBPQ, (by rw [show sarea (V 4) (V 0) (V 5) = -sarea (V 0) (V 4) (V 5) by unfold sarea; ring]; linarith only [hAPQ])⟩ ⟨hABR, hBPR, (by rw [show sarea (V 4) (V 0) (V 6) = -sarea (V 0) (V 4) (V 6) by unfold sarea; ring]; linarith only [hAPR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .three z 0 1 4 (by decide) (by decide) (by decide)]
      norm_num [σ, K]
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by simp [affineFactor, σ]; linarith only [h.spreads.2]
  exact List.forall_mem_nil _

theorem rowT2_geometry {z : ℕ → ℝ}
    (h : Placement .three z)
    (givenAPQ : 0 < sarea (config .three z 0) (config .three z 4) (config .three z 5))
    (givenBQR : sarea (config .three z 1) (config .three z 5) (config .three z 6) < 0)
    : False := by
  let V := config .three z
  have hBCP : 0 < sarea (V 1) (V 2) (V 4) := h.P_in.2.1
  have hCDP : 0 < sarea (V 2) (V 3) (V 4) := h.P_in.2.2.1
  have hADP : sarea (V 0) (V 3) (V 4) < 0 := by
    have h := (h.P_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 4))
    rw [show sarea (V 3) (V 0) (V 4) = -sarea (V 0) (V 3) (V 4) by unfold sarea; ring] at h
    linarith only [h]
  have hACP : 0 < sarea (V 0) (V 2) (V 4) := by rw [diag_AC]; change 0 < z 3; linarith only [h.magnitude_pos 3 (by decide) (by decide)]
  have hBDP : sarea (V 1) (V 3) (V 4) < 0 := by rw [diag_BD]; change -z 2 < 0; linarith only [h.magnitude_pos 2 (by decide) (by decide)]
  have hBCQ : 0 < sarea (V 1) (V 2) (V 5) := h.Q_in.2.1
  have hCDQ : 0 < sarea (V 2) (V 3) (V 5) := h.Q_in.2.2.1
  have hADQ : sarea (V 0) (V 3) (V 5) < 0 := by
    have h := (h.Q_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 5))
    rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring] at h
    linarith only [h]
  have hACQ : 0 < sarea (V 0) (V 2) (V 5) := by rw [diag_AC]; change 0 < z 5; linarith only [h.magnitude_pos 5 (by decide) (by decide)]
  have hBDQ : 0 < sarea (V 1) (V 3) (V 5) := by rw [diag_BD]; change 0 < -(-z 4); linarith only [h.magnitude_pos 4 (by decide) (by decide)]
  have hBCR : 0 < sarea (V 1) (V 2) (V 6) := h.R_in.2.1
  have hCDR : 0 < sarea (V 2) (V 3) (V 6) := h.R_in.2.2.1
  have hADR : sarea (V 0) (V 3) (V 6) < 0 := by
    have h := (h.R_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 6))
    rw [show sarea (V 3) (V 0) (V 6) = -sarea (V 0) (V 3) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hACR : sarea (V 0) (V 2) (V 6) < 0 := by rw [diag_AC]; change -z 7 < 0; linarith only [h.magnitude_pos 7 (by decide) (by decide)]
  have hBDR : 0 < sarea (V 1) (V 3) (V 6) := by rw [diag_BD]; change 0 < -(-z 6); linarith only [h.magnitude_pos 6 (by decide) (by decide)]
  have hAPQ : 0 < sarea (V 0) (V 4) (V 5) := givenAPQ
  have hBQR : sarea (V 1) (V 5) (V 6) < 0 := givenBQR
  have inferredAQR : 0 < sarea (V 0) (V 6) (V 5) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 0)) (M := (V 6))
      ⟨hACQ, hCDQ, (by rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring]; linarith only [hADQ])⟩
      (by rw [sarea_self₁₃])
      (show 0 ≤ sarea (V 0) (V 6) (V 2) from (show 0 < sarea (V 0) (V 6) (V 2) from (by rw [show sarea (V 0) (V 6) (V 2) = -sarea (V 0) (V 2) (V 6) by unfold sarea; ring]; linarith only [hACR])).le)
      (show 0 ≤ sarea (V 0) (V 6) (V 3) from (show 0 < sarea (V 0) (V 6) (V 3) from (by rw [show sarea (V 0) (V 6) (V 3) = -sarea (V 0) (V 3) (V 6) by unfold sarea; ring]; linarith only [hADR])).le)) (clearance_ne h.clearance 0 6 5 (by decide) (by decide) (by decide)).symm
  have hAQR : sarea (V 0) (V 5) (V 6) < 0 := by
    have h := (inferredAQR : 0 < sarea (V 0) (V 6) (V 5))
    rw [show sarea (V 0) (V 6) (V 5) = -sarea (V 0) (V 5) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have inferredBPR : 0 < sarea (V 6) (V 1) (V 4) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 6)) (M := (V 1))
      ⟨hBCP, hCDP, (by rw [show sarea (V 3) (V 1) (V 4) = -sarea (V 1) (V 3) (V 4) by unfold sarea; ring]; linarith only [hBDP])⟩
      (by rw [sarea_self₂₃])
      (show 0 ≤ sarea (V 6) (V 1) (V 2) from (show 0 < sarea (V 6) (V 1) (V 2) from (by rw [show sarea (V 6) (V 1) (V 2) = sarea (V 1) (V 2) (V 6) by unfold sarea; ring]; linarith only [hBCR])).le)
      (show 0 ≤ sarea (V 6) (V 1) (V 3) from (show 0 < sarea (V 6) (V 1) (V 3) from (by rw [show sarea (V 6) (V 1) (V 3) = sarea (V 1) (V 3) (V 6) by unfold sarea; ring]; linarith only [hBDR])).le)) (clearance_ne h.clearance 6 1 4 (by decide) (by decide) (by decide)).symm
  have hBPR : 0 < sarea (V 1) (V 4) (V 6) := by
    have h := (inferredBPR : 0 < sarea (V 6) (V 1) (V 4))
    rw [show sarea (V 6) (V 1) (V 4) = sarea (V 1) (V 4) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have inferredCPR : 0 < sarea (V 6) (V 2) (V 4) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 6)) (M := (V 2))
      ⟨hACP, hCDP, (by rw [show sarea (V 3) (V 0) (V 4) = -sarea (V 0) (V 3) (V 4) by unfold sarea; ring]; linarith only [hADP])⟩
      (show 0 ≤ sarea (V 6) (V 2) (V 0) from (show 0 < sarea (V 6) (V 2) (V 0) from (by rw [show sarea (V 6) (V 2) (V 0) = -sarea (V 0) (V 2) (V 6) by unfold sarea; ring]; linarith only [hACR])).le)
      (by rw [sarea_self₂₃])
      (show 0 ≤ sarea (V 6) (V 2) (V 3) from (show 0 < sarea (V 6) (V 2) (V 3) from (by rw [show sarea (V 6) (V 2) (V 3) = sarea (V 2) (V 3) (V 6) by unfold sarea; ring]; linarith only [hCDR])).le)) (clearance_ne h.clearance 6 2 4 (by decide) (by decide) (by decide)).symm
  have hCPR : 0 < sarea (V 2) (V 4) (V 6) := by
    have h := (inferredCPR : 0 < sarea (V 6) (V 2) (V 4))
    rw [show sarea (V 6) (V 2) (V 4) = sarea (V 2) (V 4) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have inferredCQR : 0 < sarea (V 6) (V 2) (V 5) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 6)) (M := (V 2))
      ⟨hACQ, hCDQ, (by rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring]; linarith only [hADQ])⟩
      (show 0 ≤ sarea (V 6) (V 2) (V 0) from (show 0 < sarea (V 6) (V 2) (V 0) from (by rw [show sarea (V 6) (V 2) (V 0) = -sarea (V 0) (V 2) (V 6) by unfold sarea; ring]; linarith only [hACR])).le)
      (by rw [sarea_self₂₃])
      (show 0 ≤ sarea (V 6) (V 2) (V 3) from (show 0 < sarea (V 6) (V 2) (V 3) from (by rw [show sarea (V 6) (V 2) (V 3) = sarea (V 2) (V 3) (V 6) by unfold sarea; ring]; linarith only [hCDR])).le)) (clearance_ne h.clearance 6 2 5 (by decide) (by decide) (by decide)).symm
  have hCQR : 0 < sarea (V 2) (V 5) (V 6) := by
    have h := (inferredCQR : 0 < sarea (V 6) (V 2) (V 5))
    rw [show sarea (V 6) (V 2) (V 5) = sarea (V 2) (V 5) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have inferredDPR : 0 < sarea (V 3) (V 6) (V 4) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 3)) (M := (V 6))
      ⟨hBCP, hCDP, (by rw [show sarea (V 3) (V 1) (V 4) = -sarea (V 1) (V 3) (V 4) by unfold sarea; ring]; linarith only [hBDP])⟩
      (show 0 ≤ sarea (V 3) (V 6) (V 1) from (show 0 < sarea (V 3) (V 6) (V 1) from (by rw [show sarea (V 3) (V 6) (V 1) = sarea (V 1) (V 3) (V 6) by unfold sarea; ring]; linarith only [hBDR])).le)
      (show 0 ≤ sarea (V 3) (V 6) (V 2) from (show 0 < sarea (V 3) (V 6) (V 2) from (by rw [show sarea (V 3) (V 6) (V 2) = sarea (V 2) (V 3) (V 6) by unfold sarea; ring]; linarith only [hCDR])).le)
      (by rw [sarea_self₁₃])) (clearance_ne h.clearance 3 6 4 (by decide) (by decide) (by decide)).symm
  have hDPR : sarea (V 3) (V 4) (V 6) < 0 := by
    have h := (inferredDPR : 0 < sarea (V 3) (V 6) (V 4))
    rw [show sarea (V 3) (V 6) (V 4) = -sarea (V 3) (V 4) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hDQR : 0 < sarea (V 3) (V 5) (V 6) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 3)) (M := (V 5))
      ⟨hBCR, hCQR, (by rw [show sarea (V 5) (V 1) (V 6) = -sarea (V 1) (V 5) (V 6) by unfold sarea; ring]; linarith only [hBQR])⟩
      (show 0 ≤ sarea (V 3) (V 5) (V 1) from (show 0 < sarea (V 3) (V 5) (V 1) from (by rw [show sarea (V 3) (V 5) (V 1) = sarea (V 1) (V 3) (V 5) by unfold sarea; ring]; linarith only [hBDQ])).le)
      (show 0 ≤ sarea (V 3) (V 5) (V 2) from (show 0 < sarea (V 3) (V 5) (V 2) from (by rw [show sarea (V 3) (V 5) (V 2) = sarea (V 2) (V 3) (V 5) by unfold sarea; ring]; linarith only [hCDQ])).le)
      (by rw [sarea_self₂₃])) (clearance_ne h.clearance 3 5 6 (by decide) (by decide) (by decide)).symm
  have inferredPQR : 0 < sarea (V 5) (V 6) (V 4) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 5)) (M := (V 6))
      ⟨hCDP, (by rw [show sarea (V 3) (V 6) (V 4) = -sarea (V 3) (V 4) (V 6) by unfold sarea; ring]; linarith only [hDPR]), (by rw [show sarea (V 6) (V 2) (V 4) = sarea (V 2) (V 4) (V 6) by unfold sarea; ring]; linarith only [hCPR])⟩
      (show 0 ≤ sarea (V 5) (V 6) (V 2) from (show 0 < sarea (V 5) (V 6) (V 2) from (by rw [show sarea (V 5) (V 6) (V 2) = sarea (V 2) (V 5) (V 6) by unfold sarea; ring]; linarith only [hCQR])).le)
      (show 0 ≤ sarea (V 5) (V 6) (V 3) from (show 0 < sarea (V 5) (V 6) (V 3) from (by rw [show sarea (V 5) (V 6) (V 3) = sarea (V 3) (V 5) (V 6) by unfold sarea; ring]; linarith only [hDQR])).le)
      (by rw [sarea_self₂₃])) (clearance_ne h.clearance 5 6 4 (by decide) (by decide) (by decide)).symm
  have hPQR : 0 < sarea (V 4) (V 5) (V 6) := by
    have h := (inferredPQR : 0 < sarea (V 5) (V 6) (V 4))
    rw [show sarea (V 5) (V 6) (V 4) = sarea (V 4) (V 5) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  apply rowT2_false (unitCoordinates .three z) (unitCoordinates_mem h.box)
  simp only [factorsT2, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 3 5 (by decide) (by decide) (by decide) false (neg_pos.mpr hADQ)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 4 5 (by decide) (by decide) (by decide) true hAPQ
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 5 6 (by decide) (by decide) (by decide) false (neg_pos.mpr hAQR)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 1 4 6 (by decide) (by decide) (by decide) true hBPR
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 1 5 6 (by decide) (by decide) (by decide) false (neg_pos.mpr hBQR)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 3 4 (by decide) (by decide) (by decide) true hCDP
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 4 6 (by decide) (by decide) (by decide) true hCPR
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 1 2 5 6 (by decide) ⟨hBCR, hCQR, (by rw [show sarea (V 5) (V 1) (V 6) = -sarea (V 1) (V 5) (V 6) by unfold sarea; ring]; linarith only [hBQR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .three z 1 2 5 (by decide) (by decide) (by decide)]
      norm_num [σ, K]
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 1 3 5 6 (by decide) ⟨hBDR, hDQR, (by rw [show sarea (V 5) (V 1) (V 6) = -sarea (V 1) (V 5) (V 6) by unfold sarea; ring]; linarith only [hBQR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .three z 1 3 5 (by decide) (by decide) (by decide)]
      norm_num [σ, K]
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 1 4 5 6 (by decide) ⟨hBPR, hPQR, (by rw [show sarea (V 5) (V 1) (V 6) = -sarea (V 1) (V 5) (V 6) by unfold sarea; ring]; linarith only [hBQR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .three z 1 4 5 (by decide) (by decide) (by decide)]
      norm_num [σ, K]
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 10 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact by simp [affineFactor, σ]; linarith only [h.spreads.1]
  refine ⟨?_, ?_⟩
  · exact by simp [affineFactor, σ]; linarith only [h.spreads.2]
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 3 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 7 (by decide)
  exact List.forall_mem_nil _

theorem rowT3_geometry {z : ℕ → ℝ}
    (h : Placement .three z)
    (givenAPQ : 0 < sarea (config .three z 0) (config .three z 4) (config .three z 5))
    (givenBQR : 0 < sarea (config .three z 1) (config .three z 5) (config .three z 6))
    (givenCPQ : 0 < sarea (config .three z 2) (config .three z 4) (config .three z 5))
    : False := by
  let V := config .three z
  obtain ⟨detABC, -, -, -⟩ := hull_determinants (p := .three) (z := z)
  have hABC : 0 < sarea (V 0) (V 1) (V 2) := by linarith only [detABC, h.b_pos]
  have hBCP : 0 < sarea (V 1) (V 2) (V 4) := h.P_in.2.1
  have hCDP : 0 < sarea (V 2) (V 3) (V 4) := h.P_in.2.2.1
  have hADP : sarea (V 0) (V 3) (V 4) < 0 := by
    have h := (h.P_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 4))
    rw [show sarea (V 3) (V 0) (V 4) = -sarea (V 0) (V 3) (V 4) by unfold sarea; ring] at h
    linarith only [h]
  have hACP : 0 < sarea (V 0) (V 2) (V 4) := by rw [diag_AC]; change 0 < z 3; linarith only [h.magnitude_pos 3 (by decide) (by decide)]
  have hBDP : sarea (V 1) (V 3) (V 4) < 0 := by rw [diag_BD]; change -z 2 < 0; linarith only [h.magnitude_pos 2 (by decide) (by decide)]
  have hBCQ : 0 < sarea (V 1) (V 2) (V 5) := h.Q_in.2.1
  have hCDQ : 0 < sarea (V 2) (V 3) (V 5) := h.Q_in.2.2.1
  have hADQ : sarea (V 0) (V 3) (V 5) < 0 := by
    have h := (h.Q_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 5))
    rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring] at h
    linarith only [h]
  have hACQ : 0 < sarea (V 0) (V 2) (V 5) := by rw [diag_AC]; change 0 < z 5; linarith only [h.magnitude_pos 5 (by decide) (by decide)]
  have hBDQ : 0 < sarea (V 1) (V 3) (V 5) := by rw [diag_BD]; change 0 < -(-z 4); linarith only [h.magnitude_pos 4 (by decide) (by decide)]
  have hABR : 0 < sarea (V 0) (V 1) (V 6) := h.R_in.1
  have hBCR : 0 < sarea (V 1) (V 2) (V 6) := h.R_in.2.1
  have hCDR : 0 < sarea (V 2) (V 3) (V 6) := h.R_in.2.2.1
  have hADR : sarea (V 0) (V 3) (V 6) < 0 := by
    have h := (h.R_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 6))
    rw [show sarea (V 3) (V 0) (V 6) = -sarea (V 0) (V 3) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hACR : sarea (V 0) (V 2) (V 6) < 0 := by rw [diag_AC]; change -z 7 < 0; linarith only [h.magnitude_pos 7 (by decide) (by decide)]
  have hBDR : 0 < sarea (V 1) (V 3) (V 6) := by rw [diag_BD]; change 0 < -(-z 6); linarith only [h.magnitude_pos 6 (by decide) (by decide)]
  have hAPQ : 0 < sarea (V 0) (V 4) (V 5) := givenAPQ
  have hBQR : 0 < sarea (V 1) (V 5) (V 6) := givenBQR
  have hCPQ : 0 < sarea (V 2) (V 4) (V 5) := givenCPQ
  have inferredAPR : 0 < sarea (V 0) (V 6) (V 4) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 0)) (M := (V 6))
      ⟨hACP, hCDP, (by rw [show sarea (V 3) (V 0) (V 4) = -sarea (V 0) (V 3) (V 4) by unfold sarea; ring]; linarith only [hADP])⟩
      (by rw [sarea_self₁₃])
      (show 0 ≤ sarea (V 0) (V 6) (V 2) from (show 0 < sarea (V 0) (V 6) (V 2) from (by rw [show sarea (V 0) (V 6) (V 2) = -sarea (V 0) (V 2) (V 6) by unfold sarea; ring]; linarith only [hACR])).le)
      (show 0 ≤ sarea (V 0) (V 6) (V 3) from (show 0 < sarea (V 0) (V 6) (V 3) from (by rw [show sarea (V 0) (V 6) (V 3) = -sarea (V 0) (V 3) (V 6) by unfold sarea; ring]; linarith only [hADR])).le)) (clearance_ne h.clearance 0 6 4 (by decide) (by decide) (by decide)).symm
  have hAPR : sarea (V 0) (V 4) (V 6) < 0 := by
    have h := (inferredAPR : 0 < sarea (V 0) (V 6) (V 4))
    rw [show sarea (V 0) (V 6) (V 4) = -sarea (V 0) (V 4) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have inferredAQR : 0 < sarea (V 0) (V 6) (V 5) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 0)) (M := (V 6))
      ⟨hACQ, hCDQ, (by rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring]; linarith only [hADQ])⟩
      (by rw [sarea_self₁₃])
      (show 0 ≤ sarea (V 0) (V 6) (V 2) from (show 0 < sarea (V 0) (V 6) (V 2) from (by rw [show sarea (V 0) (V 6) (V 2) = -sarea (V 0) (V 2) (V 6) by unfold sarea; ring]; linarith only [hACR])).le)
      (show 0 ≤ sarea (V 0) (V 6) (V 3) from (show 0 < sarea (V 0) (V 6) (V 3) from (by rw [show sarea (V 0) (V 6) (V 3) = -sarea (V 0) (V 3) (V 6) by unfold sarea; ring]; linarith only [hADR])).le)) (clearance_ne h.clearance 0 6 5 (by decide) (by decide) (by decide)).symm
  have hAQR : sarea (V 0) (V 5) (V 6) < 0 := by
    have h := (inferredAQR : 0 < sarea (V 0) (V 6) (V 5))
    rw [show sarea (V 0) (V 6) (V 5) = -sarea (V 0) (V 5) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have inferredDPQ : 0 < sarea (V 3) (V 5) (V 4) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 3)) (M := (V 5))
      ⟨hBCP, hCDP, (by rw [show sarea (V 3) (V 1) (V 4) = -sarea (V 1) (V 3) (V 4) by unfold sarea; ring]; linarith only [hBDP])⟩
      (show 0 ≤ sarea (V 3) (V 5) (V 1) from (show 0 < sarea (V 3) (V 5) (V 1) from (by rw [show sarea (V 3) (V 5) (V 1) = sarea (V 1) (V 3) (V 5) by unfold sarea; ring]; linarith only [hBDQ])).le)
      (show 0 ≤ sarea (V 3) (V 5) (V 2) from (show 0 < sarea (V 3) (V 5) (V 2) from (by rw [show sarea (V 3) (V 5) (V 2) = sarea (V 2) (V 3) (V 5) by unfold sarea; ring]; linarith only [hCDQ])).le)
      (by rw [sarea_self₁₃])) (clearance_ne h.clearance 3 5 4 (by decide) (by decide) (by decide)).symm
  have hDPQ : sarea (V 3) (V 4) (V 5) < 0 := by
    have h := (inferredDPQ : 0 < sarea (V 3) (V 5) (V 4))
    rw [show sarea (V 3) (V 5) (V 4) = -sarea (V 3) (V 4) (V 5) by unfold sarea; ring] at h
    linarith only [h]
  have inferredDPR : 0 < sarea (V 3) (V 6) (V 4) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 3)) (M := (V 6))
      ⟨hBCP, hCDP, (by rw [show sarea (V 3) (V 1) (V 4) = -sarea (V 1) (V 3) (V 4) by unfold sarea; ring]; linarith only [hBDP])⟩
      (show 0 ≤ sarea (V 3) (V 6) (V 1) from (show 0 < sarea (V 3) (V 6) (V 1) from (by rw [show sarea (V 3) (V 6) (V 1) = sarea (V 1) (V 3) (V 6) by unfold sarea; ring]; linarith only [hBDR])).le)
      (show 0 ≤ sarea (V 3) (V 6) (V 2) from (show 0 < sarea (V 3) (V 6) (V 2) from (by rw [show sarea (V 3) (V 6) (V 2) = sarea (V 2) (V 3) (V 6) by unfold sarea; ring]; linarith only [hCDR])).le)
      (by rw [sarea_self₁₃])) (clearance_ne h.clearance 3 6 4 (by decide) (by decide) (by decide)).symm
  have hDPR : sarea (V 3) (V 4) (V 6) < 0 := by
    have h := (inferredDPR : 0 < sarea (V 3) (V 6) (V 4))
    rw [show sarea (V 3) (V 6) (V 4) = -sarea (V 3) (V 4) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  apply rowT3_false (unitCoordinates .three z) (unitCoordinates_mem h.box)
  simp only [factorsT3, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 1 2 (by decide) (by decide) (by decide) true hABC
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 1 6 (by decide) (by decide) (by decide) true hABR
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 3 5 (by decide) (by decide) (by decide) false (neg_pos.mpr hADQ)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 3 6 (by decide) (by decide) (by decide) false (neg_pos.mpr hADR)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 1 5 6 (by decide) (by decide) (by decide) true hBQR
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 3 4 (by decide) (by decide) (by decide) true hCDP
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 3 5 (by decide) (by decide) (by decide) true hCDQ
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 4 5 (by decide) (by decide) (by decide) true hCPQ
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 0 1 5 6 (by decide) ⟨hABR, hBQR, (by rw [show sarea (V 5) (V 0) (V 6) = -sarea (V 0) (V 5) (V 6) by unfold sarea; ring]; linarith only [hAQR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .three z 0 1 5 (by decide) (by decide) (by decide)]
      norm_num [σ, K]
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 2 3 5 4 (by decide) ⟨hCDP, (by rw [show sarea (V 3) (V 5) (V 4) = -sarea (V 3) (V 4) (V 5) by unfold sarea; ring]; linarith only [hDPQ]), (by rw [show sarea (V 5) (V 2) (V 4) = sarea (V 2) (V 4) (V 5) by unfold sarea; ring]; linarith only [hCPQ])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .three z 2 3 5 (by decide) (by decide) (by decide)]
      norm_num [σ, K]
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 1 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 10 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 11 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 13 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 14 (by decide)
  refine ⟨?_, ?_⟩
  · exact by simp [affineFactor, σ]; linarith only [h.spreads.1]
  refine ⟨?_, ?_⟩
  · exact by simp [affineFactor, σ]; linarith only [h.spreads.2]
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 2 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 3 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 4 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 7 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 8 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 9 (by decide)
  exact List.forall_mem_nil _

theorem rowT4_geometry {z : ℕ → ℝ}
    (h : Placement .three z)
    (givenAPQ : 0 < sarea (config .three z 0) (config .three z 4) (config .three z 5))
    (givenBQR : 0 < sarea (config .three z 1) (config .three z 5) (config .three z 6))
    (givenCPQ : sarea (config .three z 2) (config .three z 4) (config .three z 5) < 0)
    : False := by
  let V := config .three z
  have hBCP : 0 < sarea (V 1) (V 2) (V 4) := h.P_in.2.1
  have hCDP : 0 < sarea (V 2) (V 3) (V 4) := h.P_in.2.2.1
  have hADP : sarea (V 0) (V 3) (V 4) < 0 := by
    have h := (h.P_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 4))
    rw [show sarea (V 3) (V 0) (V 4) = -sarea (V 0) (V 3) (V 4) by unfold sarea; ring] at h
    linarith only [h]
  have hACP : 0 < sarea (V 0) (V 2) (V 4) := by rw [diag_AC]; change 0 < z 3; linarith only [h.magnitude_pos 3 (by decide) (by decide)]
  have hBDP : sarea (V 1) (V 3) (V 4) < 0 := by rw [diag_BD]; change -z 2 < 0; linarith only [h.magnitude_pos 2 (by decide) (by decide)]
  have hBCQ : 0 < sarea (V 1) (V 2) (V 5) := h.Q_in.2.1
  have hCDQ : 0 < sarea (V 2) (V 3) (V 5) := h.Q_in.2.2.1
  have hADQ : sarea (V 0) (V 3) (V 5) < 0 := by
    have h := (h.Q_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 5))
    rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring] at h
    linarith only [h]
  have hACQ : 0 < sarea (V 0) (V 2) (V 5) := by rw [diag_AC]; change 0 < z 5; linarith only [h.magnitude_pos 5 (by decide) (by decide)]
  have hBDQ : 0 < sarea (V 1) (V 3) (V 5) := by rw [diag_BD]; change 0 < -(-z 4); linarith only [h.magnitude_pos 4 (by decide) (by decide)]
  have hABR : 0 < sarea (V 0) (V 1) (V 6) := h.R_in.1
  have hBCR : 0 < sarea (V 1) (V 2) (V 6) := h.R_in.2.1
  have hCDR : 0 < sarea (V 2) (V 3) (V 6) := h.R_in.2.2.1
  have hADR : sarea (V 0) (V 3) (V 6) < 0 := by
    have h := (h.R_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 6))
    rw [show sarea (V 3) (V 0) (V 6) = -sarea (V 0) (V 3) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hACR : sarea (V 0) (V 2) (V 6) < 0 := by rw [diag_AC]; change -z 7 < 0; linarith only [h.magnitude_pos 7 (by decide) (by decide)]
  have hBDR : 0 < sarea (V 1) (V 3) (V 6) := by rw [diag_BD]; change 0 < -(-z 6); linarith only [h.magnitude_pos 6 (by decide) (by decide)]
  have hBQR : 0 < sarea (V 1) (V 5) (V 6) := givenBQR
  have hCPQ : sarea (V 2) (V 4) (V 5) < 0 := givenCPQ
  have inferredBPQ : 0 < sarea (V 5) (V 1) (V 4) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 5)) (M := (V 1))
      ⟨hBCP, hCDP, (by rw [show sarea (V 3) (V 1) (V 4) = -sarea (V 1) (V 3) (V 4) by unfold sarea; ring]; linarith only [hBDP])⟩
      (by rw [sarea_self₂₃])
      (show 0 ≤ sarea (V 5) (V 1) (V 2) from (show 0 < sarea (V 5) (V 1) (V 2) from (by rw [show sarea (V 5) (V 1) (V 2) = sarea (V 1) (V 2) (V 5) by unfold sarea; ring]; linarith only [hBCQ])).le)
      (show 0 ≤ sarea (V 5) (V 1) (V 3) from (show 0 < sarea (V 5) (V 1) (V 3) from (by rw [show sarea (V 5) (V 1) (V 3) = sarea (V 1) (V 3) (V 5) by unfold sarea; ring]; linarith only [hBDQ])).le)) (clearance_ne h.clearance 5 1 4 (by decide) (by decide) (by decide)).symm
  have hBPQ : 0 < sarea (V 1) (V 4) (V 5) := by
    have h := (inferredBPQ : 0 < sarea (V 5) (V 1) (V 4))
    rw [show sarea (V 5) (V 1) (V 4) = sarea (V 1) (V 4) (V 5) by unfold sarea; ring] at h
    linarith only [h]
  have inferredCPR : 0 < sarea (V 6) (V 2) (V 4) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 6)) (M := (V 2))
      ⟨hACP, hCDP, (by rw [show sarea (V 3) (V 0) (V 4) = -sarea (V 0) (V 3) (V 4) by unfold sarea; ring]; linarith only [hADP])⟩
      (show 0 ≤ sarea (V 6) (V 2) (V 0) from (show 0 < sarea (V 6) (V 2) (V 0) from (by rw [show sarea (V 6) (V 2) (V 0) = -sarea (V 0) (V 2) (V 6) by unfold sarea; ring]; linarith only [hACR])).le)
      (by rw [sarea_self₂₃])
      (show 0 ≤ sarea (V 6) (V 2) (V 3) from (show 0 < sarea (V 6) (V 2) (V 3) from (by rw [show sarea (V 6) (V 2) (V 3) = sarea (V 2) (V 3) (V 6) by unfold sarea; ring]; linarith only [hCDR])).le)) (clearance_ne h.clearance 6 2 4 (by decide) (by decide) (by decide)).symm
  have hCPR : 0 < sarea (V 2) (V 4) (V 6) := by
    have h := (inferredCPR : 0 < sarea (V 6) (V 2) (V 4))
    rw [show sarea (V 6) (V 2) (V 4) = sarea (V 2) (V 4) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have inferredCQR : 0 < sarea (V 6) (V 2) (V 5) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 6)) (M := (V 2))
      ⟨hACQ, hCDQ, (by rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring]; linarith only [hADQ])⟩
      (show 0 ≤ sarea (V 6) (V 2) (V 0) from (show 0 < sarea (V 6) (V 2) (V 0) from (by rw [show sarea (V 6) (V 2) (V 0) = -sarea (V 0) (V 2) (V 6) by unfold sarea; ring]; linarith only [hACR])).le)
      (by rw [sarea_self₂₃])
      (show 0 ≤ sarea (V 6) (V 2) (V 3) from (show 0 < sarea (V 6) (V 2) (V 3) from (by rw [show sarea (V 6) (V 2) (V 3) = sarea (V 2) (V 3) (V 6) by unfold sarea; ring]; linarith only [hCDR])).le)) (clearance_ne h.clearance 6 2 5 (by decide) (by decide) (by decide)).symm
  have hCQR : 0 < sarea (V 2) (V 5) (V 6) := by
    have h := (inferredCQR : 0 < sarea (V 6) (V 2) (V 5))
    rw [show sarea (V 6) (V 2) (V 5) = sarea (V 2) (V 5) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have inferredDPQ : 0 < sarea (V 3) (V 5) (V 4) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 3)) (M := (V 5))
      ⟨hBCP, hCDP, (by rw [show sarea (V 3) (V 1) (V 4) = -sarea (V 1) (V 3) (V 4) by unfold sarea; ring]; linarith only [hBDP])⟩
      (show 0 ≤ sarea (V 3) (V 5) (V 1) from (show 0 < sarea (V 3) (V 5) (V 1) from (by rw [show sarea (V 3) (V 5) (V 1) = sarea (V 1) (V 3) (V 5) by unfold sarea; ring]; linarith only [hBDQ])).le)
      (show 0 ≤ sarea (V 3) (V 5) (V 2) from (show 0 < sarea (V 3) (V 5) (V 2) from (by rw [show sarea (V 3) (V 5) (V 2) = sarea (V 2) (V 3) (V 5) by unfold sarea; ring]; linarith only [hCDQ])).le)
      (by rw [sarea_self₁₃])) (clearance_ne h.clearance 3 5 4 (by decide) (by decide) (by decide)).symm
  have hDPQ : sarea (V 3) (V 4) (V 5) < 0 := by
    have h := (inferredDPQ : 0 < sarea (V 3) (V 5) (V 4))
    rw [show sarea (V 3) (V 5) (V 4) = -sarea (V 3) (V 4) (V 5) by unfold sarea; ring] at h
    linarith only [h]
  apply rowT4_false (unitCoordinates .three z) (unitCoordinates_mem h.box)
  simp only [factorsT4, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 1 6 (by decide) (by decide) (by decide) true hABR
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 3 5 (by decide) (by decide) (by decide) false (neg_pos.mpr hADQ)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 1 2 4 (by decide) (by decide) (by decide) true hBCP
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 4 5 (by decide) (by decide) (by decide) false (neg_pos.mpr hCPQ)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 4 6 (by decide) (by decide) (by decide) true hCPR
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 3 4 5 (by decide) (by decide) (by decide) false (neg_pos.mpr hDPQ)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 0 (by decide)
  refine ⟨?_, ?_⟩
  · exact by simp [affineFactor, σ]; linarith only [h.spreads.1]
  refine ⟨?_, ?_⟩
  · exact by simp [affineFactor, σ]; linarith only [h.spreads.2]
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 6 (by decide)
  exact List.forall_mem_nil _

end Heilbronn.Ten.QuadrilateralThree
