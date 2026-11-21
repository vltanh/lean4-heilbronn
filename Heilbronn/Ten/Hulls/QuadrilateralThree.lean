module

public import Heilbronn.Ten.Hulls.QuadrilateralThree.Rows
public import Heilbronn.Ten.Hulls.QuadrilateralThree.SectorMesh

/-!
# A quadrilateral of doubled area at most one has capacity two

This is `QUADRILATERAL_THREE.md`. The diagonal normalization yields four
sector patterns. The distributed mesh supplies the rows in the same and
adjacent patterns, and the three-sector pattern splits on three actual
triangle signs. The row geometry and rational sums are checked separately.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.QuadrilateralThree

open Heilbronn.Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)
open Heilbronn.Nine.CornerFamilies (MeshLabelled)

private theorem row_same {z : ℕ → ℝ} (h : Placement .same z) : False := by
  obtain ⟨σ, hm⟩ := mesh_labels h (h.magnitude_pos 7 (by decide) (by decide))
  obtain ⟨z', h', h0, h2, h3, he⟩ := relabel_placement h σ (fun i => by fin_cases i <;> rfl)
  apply rowS_geometry h'
  rw [h0, h2, h3]
  change MeshLabelled _ _ _ (free .same z' 0) (free .same z' 1) (free .same z' 2)
  simpa only [he] using hm

private theorem row_adjacent {z : ℕ → ℝ} (h : Placement .adjacent z) : False := by
  obtain ⟨σ, hm⟩ := mesh_labels h (h.magnitude_pos 7 (by decide) (by decide))
  have hcases : σ 0 = 2 ∨ σ 1 = 2 ∨ σ 2 = 2 := by
    have ht : ∀ τ : Equiv.Perm (Fin 3), τ 0 = 2 ∨ τ 1 = 2 ∨ τ 2 = 2 := by decide +kernel
    exact ht σ
  rcases hcases with hx | hy | hz
  · let τ : Equiv.Perm (Fin 3) := (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1).trans σ
    have h0 : τ 0 = σ 1 := rfl
    have h1 : τ 1 = σ 2 := rfl
    have h2 : τ 2 = σ 0 := rfl
    obtain ⟨z', h', ha, hc, hd, he⟩ := relabel_placement h τ (adjacent_sector_perm τ (h2.trans hx))
    apply rowA1_geometry h'
    rw [ha, hc, hd]
    change MeshLabelled _ _ _ (free .adjacent z' 2) (free .adjacent z' 0) (free .adjacent z' 1)
    simpa only [he, h0, h1, h2] using hm
  · let τ : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans σ
    have h0 : τ 0 = σ 0 := rfl
    have h1 : τ 1 = σ 2 := rfl
    have h2 : τ 2 = σ 1 := rfl
    obtain ⟨z', h', ha, hc, hd, he⟩ := relabel_placement h τ (adjacent_sector_perm τ (h2.trans hy))
    apply rowA2_geometry h'
    rw [ha, hc, hd]
    change MeshLabelled _ _ _ (free .adjacent z' 0) (free .adjacent z' 2) (free .adjacent z' 1)
    simpa only [he, h0, h1, h2] using hm
  · obtain ⟨z', h', ha, hc, hd, he⟩ := relabel_placement h σ (adjacent_sector_perm σ hz)
    apply rowA3_geometry h'
    rw [ha, hc, hd]
    change MeshLabelled _ _ _ (free .adjacent z' 0) (free .adjacent z' 1) (free .adjacent z' 2)
    simpa only [he] using hm

/-- A convex quadrilateral and three further interior points have least triangle
area strictly less than `93/1000` times the quadrilateral area. -/
theorem minTriangleArea_lt_of_three_inside {A B C D P Q R : Point} (h : ConvexQuad A B C D)
    (hP : InQuad P A B C D) (hQ : InQuad Q A B C D) (hR : InQuad R A B C D) :
    minTriangleArea ![A, B, C, D, P, Q, R] < (93 / 1000 : ℝ) * quadArea A B C D := by
  by_contra! hmin
  obtain ⟨a, b, X, hraw⟩ := exists_rawPlacement h hP hQ hR hmin
  obtain ⟨p, z, h⟩ := hraw.exists_placement
  cases p
  · exact row_same h
  · exact row_adjacent h
  · exact rowO_geometry h
  · rcases lt_or_gt_of_ne (clearance_ne h.clearance 0 4 5 (by decide) (by decide) (by decide)) with hAPQ | hAPQ
    · exact rowT1_geometry h hAPQ
    · rcases lt_or_gt_of_ne (clearance_ne h.clearance 1 5 6 (by decide) (by decide) (by decide)) with hBQR | hBQR
      · exact rowT2_geometry h hAPQ hBQR
      · rcases lt_or_gt_of_ne (clearance_ne h.clearance 2 4 5 (by decide) (by decide) (by decide)) with hCPQ | hCPQ
        · exact rowT4_geometry h hAPQ hBQR hCPQ
        · exact rowT3_geometry h hAPQ hBQR hCPQ

/-- The capacity consequence for a quadrilateral of doubled area at most one. -/
theorem minTriangleArea_lt_threshold {A B C D P Q R : Point} (h : ConvexQuad A B C D)
    (hP : InQuad P A B C D) (hQ : InQuad Q A B C D) (hR : InQuad R A B C D)
    (harea : 2 * quadArea A B C D ≤ 1) : minTriangleArea ![A, B, C, D, P, Q, R] < 93 / 2000 := by
  have hm := minTriangleArea_lt_of_three_inside h hP hQ hR
  linarith only [hm, harea]

end Heilbronn.Ten.QuadrilateralThree
