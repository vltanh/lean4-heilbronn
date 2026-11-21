module

public import Heilbronn.Ten.Hulls.SquareQuadrilateralThree.Tables
public import Heilbronn.Ten.Hulls.SquareQuadrilateralThree.Geometry

/-! Geometric verification of the ten square quadrilateral capacity rows. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SquareQuadrilateralThree

open Cert.Expr QuadrilateralThree
open Heilbronn.Nine.CornerFamilies (MeshLabelled mesh_ccw)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem rowS_geometry {z : ℕ → ℝ}
    (h : Placement .same z .square)
    (hm : MeshLabelled (config .same z 0) (config .same z 2) (config .same z 3) (config .same z 4) (config .same z 5) (config .same z 6))
    : False := by
  let V := config .same z
  obtain ⟨-, -, detACD, -⟩ := hull_determinants (p := .same) (z := z)
  have hp : 0 < sarea (V 0) (V 2) (V 3) := by linarith only [detACD, h.b_lt_one]
  have hmeshCosts := mesh_costs h.clearance 0 2 3 4 5 6 (by decide) hp hm
  dsimp only at hmeshCosts
  norm_num [Threshold.real] at hmeshCosts
  obtain ⟨-, -, -, mesh4, mesh5, mesh6, mesh7, -, -, mesh10, mesh11, mesh12, -⟩ := mesh_ccw hp hm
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
  have hADR : sarea (V 0) (V 3) (V 6) < 0 := by
    have h := (h.R_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 6))
    rw [show sarea (V 3) (V 0) (V 6) = -sarea (V 0) (V 3) (V 6) by unfold sarea; ring] at h
    linarith only [h]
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
  have hDQR : 0 < sarea (V 3) (V 5) (V 6) := mesh10
  have hAPQ : 0 < sarea (V 0) (V 4) (V 5) := mesh11
  have hCQR : 0 < sarea (V 2) (V 5) (V 6) := mesh12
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
  apply rowS_false (unitCoordinates .same z .square) (unitCoordinates_mem h.box)
  simp only [factorsS, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 1 5 (by decide) (by decide) (by decide) true hABQ
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 1 6 (by decide) (by decide) (by decide) true hABR
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 3 5 (by decide) (by decide) (by decide) false (neg_pos.mpr hADQ)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 3 6 (by decide) (by decide) (by decide) false (neg_pos.mpr hADR)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 1 2 6 (by decide) (by decide) (by decide) true hBCR
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 3 4 (by decide) (by decide) (by decide) true hCDP
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 5 6 (by decide) (by decide) (by decide) true hCQR
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_quad_cost h.clearance 0 1 2 5 6 (by decide) ⟨hABR, hBCR, hCQR, (by rw [show sarea (V 5) (V 0) (V 6) = -sarea (V 0) (V 5) (V 6) by unfold sarea; ring]; linarith only [hAQR])⟩
      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .same z 0 1 2 (by decide) (by decide) (by decide) .square, eval_tri_at .same z 0 2 5 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 1 2 5 6 (by decide) ⟨hBCR, hCQR, (by rw [show sarea (V 5) (V 1) (V 6) = -sarea (V 1) (V 5) (V 6) by unfold sarea; ring]; linarith only [hBQR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .same z 1 2 5 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real, K] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_quad_cost h.clearance 2 3 5 6 4 (by decide) ⟨hCDP, (by rw [show sarea (V 3) (V 5) (V 4) = -sarea (V 3) (V 4) (V 5) by unfold sarea; ring]; linarith only [hDPQ]), (by rw [show sarea (V 5) (V 6) (V 4) = sarea (V 4) (V 5) (V 6) by unfold sarea; ring]; linarith only [hPQR]), (by rw [show sarea (V 6) (V 2) (V 4) = sarea (V 2) (V 4) (V 6) by unfold sarea; ring]; linarith only [hCPR])⟩
      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .same z 2 3 5 (by decide) (by decide) (by decide) .square, eval_tri_at .same z 2 5 6 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real] at hcap ⊢
      linarith only [hcap]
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
  refine ⟨?_, ?_⟩
  · exact by
      simp only [earFactor, eval_minus, eval_k]
      rw [eval_tri_at .same z 0 2 3 (by decide) (by decide) (by decide) .square, eval_tri_at .same z 0 2 6 (by decide) (by decide) (by decide) .square]
      norm_num [J, Threshold.rat]
      linarith only [hmeshCosts.2.1]
  refine ⟨?_, ?_⟩
  · exact by
      simp only [earFactor, eval_minus, eval_k]
      rw [eval_tri_at .same z 0 2 3 (by decide) (by decide) (by decide) .square, eval_tri_at .same z 3 0 5 (by decide) (by decide) (by decide) .square]
      norm_num [J, Threshold.rat]
      linarith only [hmeshCosts.2.2.2]
  refine ⟨?_, ?_⟩
  · exact by
      simp only [connectorFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .same z 0 6 5 (by decide) (by decide) (by decide) .square, eval_tri_at .same z 2 4 6 (by decide) (by decide) (by decide) .square, eval_tri_at .same z 3 5 4 (by decide) (by decide) (by decide) .square]
      norm_num [J, Threshold.rat]
      linarith only [hmeshCosts.1]
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 4 5 6 (by decide) (by decide) (by decide) true hPQR
  exact List.forall_mem_nil _

theorem rowA1_geometry {z : ℕ → ℝ}
    (h : Placement .adjacent z .square)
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
  apply rowA1_false (unitCoordinates .adjacent z .square) (unitCoordinates_mem h.box)
  simp only [factorsA1, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 0 6 3 4 (by decide) ⟨(by rw [show sarea (V 0) (V 6) (V 4) = -sarea (V 0) (V 4) (V 6) by unfold sarea; ring]; linarith only [hAPR]), (by rw [show sarea (V 6) (V 3) (V 4) = sarea (V 3) (V 4) (V 6) by unfold sarea; ring]; linarith only [hDPR]), (by rw [show sarea (V 3) (V 0) (V 4) = -sarea (V 0) (V 3) (V 4) by unfold sarea; ring]; linarith only [hADP])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, Bool.false_eq_true, ite_false]
      rw [eval_tri_at .adjacent z 0 3 6 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real, K] at hcap ⊢
      rw [sarea_swap₂₃ (V 0) (V 3) (V 6)] at hcap
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := two_triangle_cost h.clearance 1 2 6 4 5 (by decide) ⟨hBCP, (by rw [show sarea (V 2) (V 6) (V 4) = -sarea (V 2) (V 4) (V 6) by unfold sarea; ring]; linarith only [hCPR]), (by rw [show sarea (V 6) (V 1) (V 4) = sarea (V 1) (V 4) (V 6) by unfold sarea; ring]; linarith only [hBPR])⟩ ⟨hBCQ, (by rw [show sarea (V 2) (V 6) (V 5) = -sarea (V 2) (V 5) (V 6) by unfold sarea; ring]; linarith only [hCQR]), (by rw [show sarea (V 6) (V 1) (V 5) = sarea (V 1) (V 5) (V 6) by unfold sarea; ring]; linarith only [hBQR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .adjacent z 1 2 6 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real, K] at hcap ⊢
      linarith only [hcap]
  exact List.forall_mem_nil _

theorem rowA2P_geometry {z : ℕ → ℝ}
    (h : Placement .adjacent z .square)
    (hm : MeshLabelled (config .adjacent z 0) (config .adjacent z 2) (config .adjacent z 3) (config .adjacent z 4) (config .adjacent z 6) (config .adjacent z 5))
    (givenBPQ : 0 < sarea (config .adjacent z 1) (config .adjacent z 4) (config .adjacent z 5))
    : False := by
  let V := config .adjacent z
  obtain ⟨-, detABD, detACD, -⟩ := hull_determinants (p := .adjacent) (z := z)
  have hp : 0 < sarea (V 0) (V 2) (V 3) := by linarith only [detACD, h.b_lt_one]
  obtain ⟨-, -, -, mesh4, mesh5, mesh6, mesh7, mesh8, -, -, mesh11, -, mesh13⟩ := mesh_ccw hp hm
  have hABD : 0 < sarea (V 0) (V 1) (V 3) := by linarith only [detABD, h.a_pos]
  have hABP : 0 < sarea (V 0) (V 1) (V 4) := h.P_in.1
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
  have hADQ : sarea (V 0) (V 3) (V 5) < 0 := by
    have h := (h.Q_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 5))
    rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring] at h
    linarith only [h]
  have hACQ : 0 < sarea (V 0) (V 2) (V 5) := by rw [diag_AC]; change 0 < z 5; linarith only [h.magnitude_pos 5 (by decide) (by decide)]
  have hBDQ : sarea (V 1) (V 3) (V 5) < 0 := by rw [diag_BD]; change -z 4 < 0; linarith only [h.magnitude_pos 4 (by decide) (by decide)]
  have hABR : 0 < sarea (V 0) (V 1) (V 6) := h.R_in.1
  have hBCR : 0 < sarea (V 1) (V 2) (V 6) := h.R_in.2.1
  have hADR : sarea (V 0) (V 3) (V 6) < 0 := by
    have h := (h.R_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 6))
    rw [show sarea (V 3) (V 0) (V 6) = -sarea (V 0) (V 3) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hBDR : 0 < sarea (V 1) (V 3) (V 6) := by rw [diag_BD]; change 0 < -(-z 6); linarith only [h.magnitude_pos 6 (by decide) (by decide)]
  have hAQR : 0 < sarea (V 0) (V 5) (V 6) := mesh4
  have hCPQ : 0 < sarea (V 2) (V 4) (V 5) := mesh5
  have hDPR : sarea (V 3) (V 4) (V 6) < 0 := by
    have h := (mesh6 : 0 < sarea (V 3) (V 6) (V 4))
    rw [show sarea (V 3) (V 6) (V 4) = -sarea (V 3) (V 4) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hPQR : sarea (V 4) (V 5) (V 6) < 0 := by
    have h := (mesh7 : 0 < sarea (V 5) (V 4) (V 6))
    rw [show sarea (V 5) (V 4) (V 6) = -sarea (V 4) (V 5) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hAPQ : sarea (V 0) (V 4) (V 5) < 0 := by
    have h := (mesh8 : 0 < sarea (V 0) (V 5) (V 4))
    rw [show sarea (V 0) (V 5) (V 4) = -sarea (V 0) (V 4) (V 5) by unfold sarea; ring] at h
    linarith only [h]
  have hAPR : 0 < sarea (V 0) (V 4) (V 6) := mesh11
  have hDPQ : sarea (V 3) (V 4) (V 5) < 0 := by
    have h := (mesh13 : 0 < sarea (V 3) (V 5) (V 4))
    rw [show sarea (V 3) (V 5) (V 4) = -sarea (V 3) (V 4) (V 5) by unfold sarea; ring] at h
    linarith only [h]
  have hBPQ : 0 < sarea (V 1) (V 4) (V 5) := givenBPQ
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
  apply rowA2P_false (unitCoordinates .adjacent z .square) (unitCoordinates_mem h.box)
  simp only [factorsA2P, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 4 5 (by decide) (by decide) (by decide) false (neg_pos.mpr hAPQ)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 3 4 (by decide) (by decide) (by decide) true hCDP
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := two_quad_cost h.clearance 0 1 4 3 5 6 (by decide)
        ⟨hABP, (by rw [show sarea (V 1) (V 4) (V 3) = -sarea (V 1) (V 3) (V 4) by unfold sarea; ring]; linarith only [hBDP]), (by rw [show sarea (V 4) (V 3) (V 0) = -sarea (V 0) (V 3) (V 4) by unfold sarea; ring]; linarith only [hADP]), (by rw [show sarea (V 3) (V 0) (V 1) = sarea (V 0) (V 1) (V 3) by unfold sarea; ring]; linarith only [hABD])⟩ ⟨hABQ, hBPQ, (by rw [show sarea (V 4) (V 3) (V 5) = -sarea (V 3) (V 4) (V 5) by unfold sarea; ring]; linarith only [hDPQ]), (by rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring]; linarith only [hADQ])⟩ ⟨hABR, hBPR, (by rw [show sarea (V 4) (V 3) (V 6) = -sarea (V 3) (V 4) (V 6) by unfold sarea; ring]; linarith only [hDPR]), (by rw [show sarea (V 3) (V 0) (V 6) = -sarea (V 0) (V 3) (V 6) by unfold sarea; ring]; linarith only [hADR])⟩
      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .adjacent z 0 1 4 (by decide) (by decide) (by decide) .square, eval_tri_at .adjacent z 0 4 3 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_quad_cost h.clearance 0 1 4 6 5 (by decide) ⟨hABQ, hBPQ, (by rw [show sarea (V 4) (V 6) (V 5) = -sarea (V 4) (V 5) (V 6) by unfold sarea; ring]; linarith only [hPQR]), (by rw [show sarea (V 6) (V 0) (V 5) = sarea (V 0) (V 5) (V 6) by unfold sarea; ring]; linarith only [hAQR])⟩
      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .adjacent z 0 1 4 (by decide) (by decide) (by decide) .square, eval_tri_at .adjacent z 0 4 6 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 0 1 4 5 (by decide) ⟨hABQ, hBPQ, (by rw [show sarea (V 4) (V 0) (V 5) = -sarea (V 0) (V 4) (V 5) by unfold sarea; ring]; linarith only [hAPQ])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .adjacent z 0 1 4 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real, K] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_quad_cost h.clearance 0 2 4 6 5 (by decide) ⟨hACQ, hCPQ, (by rw [show sarea (V 4) (V 6) (V 5) = -sarea (V 4) (V 5) (V 6) by unfold sarea; ring]; linarith only [hPQR]), (by rw [show sarea (V 6) (V 0) (V 5) = sarea (V 0) (V 5) (V 6) by unfold sarea; ring]; linarith only [hAQR])⟩
      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .adjacent z 0 2 4 (by decide) (by decide) (by decide) .square, eval_tri_at .adjacent z 0 4 6 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 0 2 4 5 (by decide) ⟨hACQ, hCPQ, (by rw [show sarea (V 4) (V 0) (V 5) = -sarea (V 0) (V 4) (V 5) by unfold sarea; ring]; linarith only [hAPQ])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .adjacent z 0 2 4 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real, K] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 1 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 3 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hspread := abpd_spread h ⟨(by rw [show sarea (V 1) (V 4) (V 3) = -sarea (V 1) (V 3) (V 4) by unfold sarea; ring]; linarith only [hBDP]), (by rw [show sarea (V 4) (V 3) (V 0) = -sarea (V 0) (V 3) (V 4) by unfold sarea; ring]; linarith only [hADP]), (by rw [show sarea (V 3) (V 0) (V 1) = sarea (V 0) (V 1) (V 3) by unfold sarea; ring]; linarith only [hABD]), hABP⟩
        ⟨hBPQ, (by rw [show sarea (V 4) (V 3) (V 5) = -sarea (V 3) (V 4) (V 5) by unfold sarea; ring]; linarith only [hDPQ]), (by rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring]; linarith only [hADQ]), hABQ⟩ ⟨hBPR, (by rw [show sarea (V 4) (V 3) (V 6) = -sarea (V 3) (V 4) (V 6) by unfold sarea; ring]; linarith only [hDPR]), (by rw [show sarea (V 3) (V 0) (V 6) = -sarea (V 0) (V 3) (V 6) by unfold sarea; ring]; linarith only [hADR]), hABR⟩
        (mul_neg_of_neg_of_pos hBDQ hBDR) (mul_neg_of_pos_of_neg (by rw [show sarea (V 4) (V 0) (V 5) = -sarea (V 0) (V 4) (V 5) by unfold sarea; ring]; linarith only [hAPQ]) (by rw [show sarea (V 4) (V 0) (V 6) = -sarea (V 0) (V 4) (V 6) by unfold sarea; ring]; linarith only [hAPR]))
      simp only [spreadFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .adjacent z 0 1 4 (by decide) (by decide) (by decide) .square, eval_tri_at .adjacent z 0 4 3 (by decide) (by decide) (by decide) .square, eval_tri_at .adjacent z 4 5 6 (by decide) (by decide) (by decide) .square, eval_tri_at .adjacent z 0 5 6 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real] at hspread ⊢
      linarith only [hspread]
  exact List.forall_mem_nil _

theorem rowA2M_geometry {z : ℕ → ℝ}
    (h : Placement .adjacent z .square)
    (hm : MeshLabelled (config .adjacent z 0) (config .adjacent z 2) (config .adjacent z 3) (config .adjacent z 4) (config .adjacent z 6) (config .adjacent z 5))
    (givenBPQ : sarea (config .adjacent z 1) (config .adjacent z 4) (config .adjacent z 5) < 0)
    : False := by
  let V := config .adjacent z
  obtain ⟨-, -, detACD, -⟩ := hull_determinants (p := .adjacent) (z := z)
  have hp : 0 < sarea (V 0) (V 2) (V 3) := by linarith only [detACD, h.b_lt_one]
  have hmeshCosts := mesh_costs h.clearance 0 2 3 4 6 5 (by decide) hp hm
  dsimp only at hmeshCosts
  norm_num [Threshold.real] at hmeshCosts
  obtain ⟨-, -, -, mesh4, mesh5, mesh6, -, mesh8, mesh9, mesh10, mesh11, mesh12, mesh13⟩ := mesh_ccw hp hm
  have hACD : 0 < sarea (V 0) (V 2) (V 3) := by linarith only [detACD, h.b_lt_one]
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
  have hACQ : 0 < sarea (V 0) (V 2) (V 5) := by rw [diag_AC]; change 0 < z 5; linarith only [h.magnitude_pos 5 (by decide) (by decide)]
  have hBDQ : sarea (V 1) (V 3) (V 5) < 0 := by rw [diag_BD]; change -z 4 < 0; linarith only [h.magnitude_pos 4 (by decide) (by decide)]
  have hABR : 0 < sarea (V 0) (V 1) (V 6) := h.R_in.1
  have hBCR : 0 < sarea (V 1) (V 2) (V 6) := h.R_in.2.1
  have hADR : sarea (V 0) (V 3) (V 6) < 0 := by
    have h := (h.R_in.2.2.2 : 0 < sarea (V 3) (V 0) (V 6))
    rw [show sarea (V 3) (V 0) (V 6) = -sarea (V 0) (V 3) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hBDR : 0 < sarea (V 1) (V 3) (V 6) := by rw [diag_BD]; change 0 < -(-z 6); linarith only [h.magnitude_pos 6 (by decide) (by decide)]
  have hAQR : 0 < sarea (V 0) (V 5) (V 6) := mesh4
  have hCPQ : 0 < sarea (V 2) (V 4) (V 5) := mesh5
  have hDPR : sarea (V 3) (V 4) (V 6) < 0 := by
    have h := (mesh6 : 0 < sarea (V 3) (V 6) (V 4))
    rw [show sarea (V 3) (V 6) (V 4) = -sarea (V 3) (V 4) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hAPQ : sarea (V 0) (V 4) (V 5) < 0 := by
    have h := (mesh8 : 0 < sarea (V 0) (V 5) (V 4))
    rw [show sarea (V 0) (V 5) (V 4) = -sarea (V 0) (V 4) (V 5) by unfold sarea; ring] at h
    linarith only [h]
  have hCPR : 0 < sarea (V 2) (V 4) (V 6) := mesh9
  have hDQR : sarea (V 3) (V 5) (V 6) < 0 := by
    have h := (mesh10 : 0 < sarea (V 3) (V 6) (V 5))
    rw [show sarea (V 3) (V 6) (V 5) = -sarea (V 3) (V 5) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hAPR : 0 < sarea (V 0) (V 4) (V 6) := mesh11
  have hCQR : sarea (V 2) (V 5) (V 6) < 0 := by
    have h := (mesh12 : 0 < sarea (V 2) (V 6) (V 5))
    rw [show sarea (V 2) (V 6) (V 5) = -sarea (V 2) (V 5) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  have hDPQ : sarea (V 3) (V 4) (V 5) < 0 := by
    have h := (mesh13 : 0 < sarea (V 3) (V 5) (V 4))
    rw [show sarea (V 3) (V 5) (V 4) = -sarea (V 3) (V 4) (V 5) by unfold sarea; ring] at h
    linarith only [h]
  have hBPQ : sarea (V 1) (V 4) (V 5) < 0 := givenBPQ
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
  apply rowA2M_false (unitCoordinates .adjacent z .square) (unitCoordinates_mem h.box)
  simp only [factorsA2M, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 1 5 (by decide) (by decide) (by decide) true hABQ
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 2 3 (by decide) (by decide) (by decide) true hACD
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 3 4 (by decide) (by decide) (by decide) false (neg_pos.mpr hADP)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 3 6 (by decide) (by decide) (by decide) false (neg_pos.mpr hADR)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 4 6 (by decide) (by decide) (by decide) true hAPR
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 1 2 4 (by decide) (by decide) (by decide) true hBCP
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 1 2 5 (by decide) (by decide) (by decide) true hBCQ
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 1 4 5 (by decide) (by decide) (by decide) false (neg_pos.mpr hBPQ)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 3 4 (by decide) (by decide) (by decide) true hCDP
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 5 6 (by decide) (by decide) (by decide) false (neg_pos.mpr hCQR)
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_quad_cost h.clearance 0 1 2 4 5 (by decide) ⟨hABQ, hBCQ, hCPQ, (by rw [show sarea (V 4) (V 0) (V 5) = -sarea (V 0) (V 4) (V 5) by unfold sarea; ring]; linarith only [hAPQ])⟩
      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .adjacent z 0 1 2 (by decide) (by decide) (by decide) .square, eval_tri_at .adjacent z 0 2 4 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_quad_cost h.clearance 0 1 2 6 5 (by decide) ⟨hABQ, hBCQ, (by rw [show sarea (V 2) (V 6) (V 5) = -sarea (V 2) (V 5) (V 6) by unfold sarea; ring]; linarith only [hCQR]), (by rw [show sarea (V 6) (V 0) (V 5) = sarea (V 0) (V 5) (V 6) by unfold sarea; ring]; linarith only [hAQR])⟩
      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .adjacent z 0 1 2 (by decide) (by decide) (by decide) .square, eval_tri_at .adjacent z 0 2 6 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_quad_cost h.clearance 0 1 5 3 6 (by decide) ⟨hABR, hBQR, (by rw [show sarea (V 5) (V 3) (V 6) = -sarea (V 3) (V 5) (V 6) by unfold sarea; ring]; linarith only [hDQR]), (by rw [show sarea (V 3) (V 0) (V 6) = -sarea (V 0) (V 3) (V 6) by unfold sarea; ring]; linarith only [hADR])⟩
      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .adjacent z 0 1 5 (by decide) (by decide) (by decide) .square, eval_tri_at .adjacent z 0 5 3 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 0 2 6 5 (by decide) ⟨hACQ, (by rw [show sarea (V 2) (V 6) (V 5) = -sarea (V 2) (V 5) (V 6) by unfold sarea; ring]; linarith only [hCQR]), (by rw [show sarea (V 6) (V 0) (V 5) = sarea (V 0) (V 5) (V 6) by unfold sarea; ring]; linarith only [hAQR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .adjacent z 0 2 6 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real, K] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 1 2 4 5 (by decide) ⟨hBCQ, hCPQ, (by rw [show sarea (V 4) (V 1) (V 5) = -sarea (V 1) (V 4) (V 5) by unfold sarea; ring]; linarith only [hBPQ])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .adjacent z 1 2 4 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real, K] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 2 3 5 4 (by decide) ⟨hCDP, (by rw [show sarea (V 3) (V 5) (V 4) = -sarea (V 3) (V 4) (V 5) by unfold sarea; ring]; linarith only [hDPQ]), (by rw [show sarea (V 5) (V 2) (V 4) = sarea (V 2) (V 4) (V 5) by unfold sarea; ring]; linarith only [hCPQ])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .adjacent z 2 3 5 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real, K] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 2 3 6 4 (by decide) ⟨hCDP, (by rw [show sarea (V 3) (V 6) (V 4) = -sarea (V 3) (V 4) (V 6) by unfold sarea; ring]; linarith only [hDPR]), (by rw [show sarea (V 6) (V 2) (V 4) = sarea (V 2) (V 4) (V 6) by unfold sarea; ring]; linarith only [hCPR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .adjacent z 2 3 6 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real, K] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 3 4 5 (by decide) (by decide) (by decide) false (neg_pos.mpr hDPQ)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 3 4 6 (by decide) (by decide) (by decide) false (neg_pos.mpr hDPR)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 3 5 6 (by decide) (by decide) (by decide) false (neg_pos.mpr hDQR)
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
  · exact by
      simp only [earFactor, eval_minus, eval_k]
      rw [eval_tri_at .adjacent z 0 2 3 (by decide) (by decide) (by decide) .square, eval_tri_at .adjacent z 0 2 5 (by decide) (by decide) (by decide) .square]
      norm_num [J, Threshold.rat]
      linarith only [hmeshCosts.2.1]
  exact List.forall_mem_nil _

theorem rowA3_geometry {z : ℕ → ℝ}
    (h : Placement .adjacent z .square)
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
  apply rowA3_false (unitCoordinates .adjacent z .square) (unitCoordinates_mem h.box)
  simp only [factorsA3, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 1 6 (by decide) (by decide) (by decide) true hABR
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 0 6 3 5 (by decide) ⟨(by rw [show sarea (V 0) (V 6) (V 5) = -sarea (V 0) (V 5) (V 6) by unfold sarea; ring]; linarith only [hAQR]), (by rw [show sarea (V 6) (V 3) (V 5) = sarea (V 3) (V 5) (V 6) by unfold sarea; ring]; linarith only [hDQR]), (by rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring]; linarith only [hADQ])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, Bool.false_eq_true, ite_false]
      rw [eval_tri_at .adjacent z 0 3 6 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real, K] at hcap ⊢
      rw [sarea_swap₂₃ (V 0) (V 3) (V 6)] at hcap
      linarith only [hcap]
  exact List.forall_mem_nil _

theorem rowO_geometry {z : ℕ → ℝ}
    (h : Placement .opposite z .square)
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
  apply rowO_false (unitCoordinates .opposite z .square) (unitCoordinates_mem h.box)
  simp only [factorsO, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 1 6 (by decide) (by decide) (by decide) true hABR
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := two_triangle_cost h.clearance 2 3 6 4 5 (by decide) ⟨hCDP, (by rw [show sarea (V 3) (V 6) (V 4) = -sarea (V 3) (V 4) (V 6) by unfold sarea; ring]; linarith only [hDPR]), (by rw [show sarea (V 6) (V 2) (V 4) = sarea (V 2) (V 4) (V 6) by unfold sarea; ring]; linarith only [hCPR])⟩ ⟨hCDQ, (by rw [show sarea (V 3) (V 6) (V 5) = -sarea (V 3) (V 5) (V 6) by unfold sarea; ring]; linarith only [hDQR]), (by rw [show sarea (V 6) (V 2) (V 5) = sarea (V 2) (V 5) (V 6) by unfold sarea; ring]; linarith only [hCQR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .opposite z 2 3 6 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real, K] at hcap ⊢
      linarith only [hcap]
  exact List.forall_mem_nil _

theorem rowT1_geometry {z : ℕ → ℝ}
    (h : Placement .three z .square)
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
  apply rowT1_false (unitCoordinates .three z .square) (unitCoordinates_mem h.box)
  simp only [factorsT1, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 3 4 (by decide) (by decide) (by decide) true hCDP
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := two_triangle_cost h.clearance 0 1 4 5 6 (by decide) ⟨hABQ, hBPQ, (by rw [show sarea (V 4) (V 0) (V 5) = -sarea (V 0) (V 4) (V 5) by unfold sarea; ring]; linarith only [hAPQ])⟩ ⟨hABR, hBPR, (by rw [show sarea (V 4) (V 0) (V 6) = -sarea (V 0) (V 4) (V 6) by unfold sarea; ring]; linarith only [hAPR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .three z 0 1 4 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real, K] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hspread := h.spreads.2
      simp [affineFactor, Threshold.rat]
      norm_num [Threshold.real] at hspread
      linarith only [hspread]
  exact List.forall_mem_nil _

theorem rowT2_geometry {z : ℕ → ℝ}
    (h : Placement .three z .square)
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
  apply rowT2_false (unitCoordinates .three z .square) (unitCoordinates_mem h.box)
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
      rw [eval_tri_at .three z 1 2 5 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real, K] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 1 3 5 6 (by decide) ⟨hBDR, hDQR, (by rw [show sarea (V 5) (V 1) (V 6) = -sarea (V 1) (V 5) (V 6) by unfold sarea; ring]; linarith only [hBQR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .three z 1 3 5 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real, K] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 1 4 5 6 (by decide) ⟨hBPR, hPQR, (by rw [show sarea (V 5) (V 1) (V 6) = -sarea (V 1) (V 5) (V 6) by unfold sarea; ring]; linarith only [hBQR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .three z 1 4 5 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real, K] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 10 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 12 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hspread := h.spreads.1
      simp [affineFactor, Threshold.rat]
      norm_num [Threshold.real] at hspread
      linarith only [hspread]
  refine ⟨?_, ?_⟩
  · exact by
      have hspread := h.spreads.2
      simp [affineFactor, Threshold.rat]
      norm_num [Threshold.real] at hspread
      linarith only [hspread]
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 3 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 6 (by decide)
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 7 (by decide)
  exact List.forall_mem_nil _

theorem rowT3_geometry {z : ℕ → ℝ}
    (h : Placement .three z .square)
    (givenAPQ : 0 < sarea (config .three z 0) (config .three z 4) (config .three z 5))
    (givenBQR : 0 < sarea (config .three z 1) (config .three z 5) (config .three z 6))
    (givenCPQ : 0 < sarea (config .three z 2) (config .three z 4) (config .three z 5))
    : False := by
  let V := config .three z
  obtain ⟨-, detABD, -, -⟩ := hull_determinants (p := .three) (z := z)
  have hABD : 0 < sarea (V 0) (V 1) (V 3) := by linarith only [detABD, h.a_pos]
  have hABP : 0 < sarea (V 0) (V 1) (V 4) := h.P_in.1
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
  have inferredPQR : 0 < sarea (V 6) (V 4) (V 5) := by
    exact lt_of_le_of_ne (chord_nonneg (L := (V 6)) (M := (V 4))
      ⟨hAPQ, (by rw [show sarea (V 4) (V 3) (V 5) = -sarea (V 3) (V 4) (V 5) by unfold sarea; ring]; linarith only [hDPQ]), (by rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring]; linarith only [hADQ])⟩
      (show 0 ≤ sarea (V 6) (V 4) (V 0) from (show 0 < sarea (V 6) (V 4) (V 0) from (by rw [show sarea (V 6) (V 4) (V 0) = -sarea (V 0) (V 4) (V 6) by unfold sarea; ring]; linarith only [hAPR])).le)
      (by rw [sarea_self₂₃])
      (show 0 ≤ sarea (V 6) (V 4) (V 3) from (show 0 < sarea (V 6) (V 4) (V 3) from (by rw [show sarea (V 6) (V 4) (V 3) = -sarea (V 3) (V 4) (V 6) by unfold sarea; ring]; linarith only [hDPR])).le)) (clearance_ne h.clearance 6 4 5 (by decide) (by decide) (by decide)).symm
  have hPQR : 0 < sarea (V 4) (V 5) (V 6) := by
    have h := (inferredPQR : 0 < sarea (V 6) (V 4) (V 5))
    rw [show sarea (V 6) (V 4) (V 5) = sarea (V 4) (V 5) (V 6) by unfold sarea; ring] at h
    linarith only [h]
  apply rowT3_false (unitCoordinates .three z .square) (unitCoordinates_mem h.box)
  simp only [factorsT3, List.forall_mem_cons]
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 1 6 (by decide) (by decide) (by decide) true hABR
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 3 5 (by decide) (by decide) (by decide) false (neg_pos.mpr hADQ)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 4 5 (by decide) (by decide) (by decide) true hAPQ
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 0 5 6 (by decide) (by decide) (by decide) false (neg_pos.mpr hAQR)
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 1 5 6 (by decide) (by decide) (by decide) true hBQR
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 3 4 (by decide) (by decide) (by decide) true hCDP
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 2 4 5 (by decide) (by decide) (by decide) true hCPQ
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := two_quad_cost h.clearance 0 1 4 3 5 6 (by decide)
        ⟨hABP, (by rw [show sarea (V 1) (V 4) (V 3) = -sarea (V 1) (V 3) (V 4) by unfold sarea; ring]; linarith only [hBDP]), (by rw [show sarea (V 4) (V 3) (V 0) = -sarea (V 0) (V 3) (V 4) by unfold sarea; ring]; linarith only [hADP]), (by rw [show sarea (V 3) (V 0) (V 1) = sarea (V 0) (V 1) (V 3) by unfold sarea; ring]; linarith only [hABD])⟩ ⟨hABQ, hBPQ, (by rw [show sarea (V 4) (V 3) (V 5) = -sarea (V 3) (V 4) (V 5) by unfold sarea; ring]; linarith only [hDPQ]), (by rw [show sarea (V 3) (V 0) (V 5) = -sarea (V 0) (V 3) (V 5) by unfold sarea; ring]; linarith only [hADQ])⟩ ⟨hABR, hBPR, (by rw [show sarea (V 4) (V 3) (V 6) = -sarea (V 3) (V 4) (V 6) by unfold sarea; ring]; linarith only [hDPR]), (by rw [show sarea (V 3) (V 0) (V 6) = -sarea (V 0) (V 3) (V 6) by unfold sarea; ring]; linarith only [hADR])⟩
      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .three z 0 1 4 (by decide) (by decide) (by decide) .square, eval_tri_at .three z 0 4 3 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_quad_cost h.clearance 0 1 4 5 6 (by decide) ⟨hABR, hBPR, hPQR, (by rw [show sarea (V 5) (V 0) (V 6) = -sarea (V 0) (V 5) (V 6) by unfold sarea; ring]; linarith only [hAQR])⟩
      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .three z 0 1 4 (by decide) (by decide) (by decide) .square, eval_tri_at .three z 0 4 5 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 0 1 5 6 (by decide) ⟨hABR, hBQR, (by rw [show sarea (V 5) (V 0) (V 6) = -sarea (V 0) (V 5) (V 6) by unfold sarea; ring]; linarith only [hAQR])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .three z 0 1 5 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real, K] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_quad_cost h.clearance 1 2 3 5 4 (by decide) ⟨hBCP, hCDP, (by rw [show sarea (V 3) (V 5) (V 4) = -sarea (V 3) (V 4) (V 5) by unfold sarea; ring]; linarith only [hDPQ]), (by rw [show sarea (V 5) (V 1) (V 4) = sarea (V 1) (V 4) (V 5) by unfold sarea; ring]; linarith only [hBPQ])⟩
      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]
      rw [eval_tri_at .three z 1 2 3 (by decide) (by decide) (by decide) .square, eval_tri_at .three z 1 3 5 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact by
      have hcap := one_triangle_cost h.clearance 2 3 5 4 (by decide) ⟨hCDP, (by rw [show sarea (V 3) (V 5) (V 4) = -sarea (V 3) (V 4) (V 5) by unfold sarea; ring]; linarith only [hDPQ]), (by rw [show sarea (V 5) (V 2) (V 4) = sarea (V 2) (V 4) (V 5) by unfold sarea; ring]; linarith only [hCPQ])⟩
      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, ite_true]
      rw [eval_tri_at .three z 2 3 5 (by decide) (by decide) (by decide) .square]
      norm_num [Threshold.rat, Threshold.real, K] at hcap ⊢
      linarith only [hcap]
  refine ⟨?_, ?_⟩
  · exact signed_factor_nonneg h.clearance 3 4 5 (by decide) (by decide) (by decide) false (neg_pos.mpr hDPQ)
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
  · exact affine_box_nonneg h.box 15 (by decide)
  refine ⟨?_, ?_⟩
  · exact by
      have hspread := h.spreads.1
      simp [affineFactor, Threshold.rat]
      norm_num [Threshold.real] at hspread
      linarith only [hspread]
  refine ⟨?_, ?_⟩
  · exact by
      have hspread := h.spreads.2
      simp [affineFactor, Threshold.rat]
      norm_num [Threshold.real] at hspread
      linarith only [hspread]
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
    (h : Placement .three z .square)
    (_givenAPQ : 0 < sarea (config .three z 0) (config .three z 4) (config .three z 5))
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
  apply rowT4_false (unitCoordinates .three z .square) (unitCoordinates_mem h.box)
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
  · exact by
      have hspread := h.spreads.1
      simp [affineFactor, Threshold.rat]
      norm_num [Threshold.real] at hspread
      linarith only [hspread]
  refine ⟨?_, ?_⟩
  · exact by
      have hspread := h.spreads.2
      simp [affineFactor, Threshold.rat]
      norm_num [Threshold.real] at hspread
      linarith only [hspread]
  refine ⟨?_, ?_⟩
  · exact affine_box_nonneg h.box 6 (by decide)
  exact List.forall_mem_nil _

end Heilbronn.Ten.SquareQuadrilateralThree
