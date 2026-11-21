module

public import Heilbronn.Ten.Hulls.QuadrilateralThree.Placement

/-! The two spread bounds for the three-sector pattern. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.QuadrilateralThree

open Heilbronn.Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

/-- In pattern `three`, `P` and `R` are separated by both diagonals. -/
theorem Placement.spreads {z : ℕ → ℝ} {t : Threshold} (h : Placement .three z t) :
    z 2 + z 6 ≤ 1 - 6 * t.real ∧ z 3 + z 7 ≤ 1 - 6 * t.real := by
  let V := config .three z
  have hPX : 0 < z 2 := h.magnitude_pos 2 (by decide) (by decide)
  have hPY : 0 < z 3 := h.magnitude_pos 3 (by decide) (by decide)
  have hRX : 0 < z 6 := h.magnitude_pos 6 (by decide) (by decide)
  have hRY : 0 < z 7 := h.magnitude_pos 7 (by decide) (by decide)
  have h1 : sarea (V 1) (V 3) (V 4) * sarea (V 1) (V 3) (V 6) < 0 := by
    rw [diag_BD, diag_BD]
    change -z 2 * -(-z 6) < 0
    simpa only [neg_neg] using mul_neg_of_neg_of_pos (neg_neg_of_pos hPX) hRX
  have h2 : sarea (V 0) (V 2) (V 4) * sarea (V 0) (V 2) (V 6) < 0 := by
    rw [diag_AC, diag_AC]
    exact mul_neg_of_pos_of_neg hPY (neg_neg_of_pos hRY)
  have hmin : t.real / 2 ≤ minTriangleArea ![V 0, V 1, V 2, V 3, V 4, V 6] :=
    min_sub (show t.real / 2 ≤ minTriangleArea V by simpa only [← t.half_eq, Clearance] using h.clearance)
      _ ![0, 1, 2, 3, 4, 6] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have ha := (QuadrilateralSpread.abs_diagonal_spread t.real_pos h.hull_convex h.P_in h.R_in h1 h2 hmin).2
  have hquad : 2 * quadArea (V 0) (V 1) (V 2) (V 3) = 1 := hull_area
  rw [hquad] at ha
  have ha := ha (by simpa using t.inv_eleven_lt.le)
  have ha' : sarea (V 3) (V 4) (V 6) - sarea (V 1) (V 4) (V 6) = -(z 2 + z 6) := by
    simp [V, config, negative, sarea]
    ring
  have hneg : 0 ≤ z 2 + z 6 := by linarith only [hPX, hRX]
  rw [ha', abs_neg, abs_of_nonneg hneg] at ha
  refine ⟨by linarith only [ha], ?_⟩
  have hconvex : ConvexQuad (V 1) (V 2) (V 3) (V 0) :=
    ⟨h.hull_convex.2.1, h.hull_convex.2.2.1, h.hull_convex.2.2.2, h.hull_convex.1⟩
  have rotate {X : Point} (hX : InQuad X (V 0) (V 1) (V 2) (V 3)) :
      InQuad X (V 1) (V 2) (V 3) (V 0) := ⟨hX.2.1, hX.2.2.1, hX.2.2.2, hX.1⟩
  have h3 : sarea (V 2) (V 0) (V 4) * sarea (V 2) (V 0) (V 6) < 0 := by
    rw [sarea_swap₁₂ (V 0) (V 2), sarea_swap₁₂ (V 0) (V 2), neg_mul_neg]
    exact h2
  have hmin' : t.real / 2 ≤ minTriangleArea ![V 1, V 2, V 3, V 0, V 4, V 6] :=
    min_sub hmin _ ![1, 2, 3, 0, 4, 5] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have hb := (QuadrilateralSpread.abs_diagonal_spread t.real_pos hconvex
    (rotate h.P_in) (rotate h.R_in) h3 h1 hmin').2
  have hquad' : 2 * quadArea (V 1) (V 2) (V 3) (V 0) = 1 := by
    unfold quadArea
    rw [sarea_cycle (V 0) (V 1) (V 3)]
    obtain ⟨-, he, -, he'⟩ := hull_determinants (p := .three) (z := z)
    change sarea (V 0) (V 1) (V 3) = z 0 at he
    change sarea (V 1) (V 2) (V 3) = 1 - z 0 at he'
    rw [he, he']
    ring
  rw [hquad'] at hb
  have hb := hb (by simpa using t.inv_eleven_lt.le)
  have hb' : sarea (V 0) (V 4) (V 6) - sarea (V 2) (V 4) (V 6) = -(z 3 + z 7) := by
    simp [V, config, negative, sarea]
    ring
  have hneg : 0 ≤ z 3 + z 7 := by linarith only [hPY, hRY]
  rw [hb', abs_neg, abs_of_nonneg hneg] at hb
  linarith only [hb]

end Heilbronn.Ten.QuadrilateralThree
