module

public import Heilbronn.Nine.TypeII.TypeII.EndpointTriangle

/-! The two-endpoint capacity bound at the ten-point working clearance. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten

open Nine.TypeII (Γsix Γsix_pos sixPoint_pos)

/-- Six points with two prescribed triangle endpoints require a larger doubled area than
`(1 - 93 / 1000)^2` at the working clearance. -/
theorem endpoint_six_small {U V W X₀ X₁ X₂ X₃ : Point}
    (hΔ : 0 < sarea U V W)
    (hu : sarea U V W ≤ (1 - 93 / 1000) ^ 2)
    (h₀ : X₀ ∈ convexHull ℝ ({U, V, W} : Set Point))
    (h₁ : X₁ ∈ convexHull ℝ ({U, V, W} : Set Point))
    (h₂ : X₂ ∈ convexHull ℝ ({U, V, W} : Set Point))
    (h₃ : X₃ ∈ convexHull ℝ ({U, V, W} : Set Point))
    (hmin : 93 / 2000 ≤ minTriangleArea ![U, V, X₀, X₁, X₂, X₃]) : False := by
  have hA : triangleArea U V W = sarea U V W / 2 := by rw [triangleArea_eq, abs_of_pos hΔ]
  rcases sixPoint_pos hΔ h₀ h₁ h₂ h₃ with hk | hg
  · rw [hA] at hk
    linarith only [hu, hk, hmin]
  · have hroot : (559 / 250 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    have hl : (4427 / 500 : ℝ) < Γsix := by unfold Γsix; linarith only [hroot]
    rw [hA] at hg
    nlinarith only [hu, hg, mul_le_mul_of_nonneg_left hmin Γsix_pos.le,
      mul_lt_mul_of_pos_right hl (by norm_num : (0 : ℝ) < 93 / 2000)]

end Heilbronn.Ten
