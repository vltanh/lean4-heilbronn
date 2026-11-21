module

public import Heilbronn.Ten.Hulls.QuadrilateralThree.SectorMesh
public import Heilbronn.Ten.Hulls.SquareQuadrilateralThree.Rows

/-!
# Quadrilateral capacity for actual points in the square

The physical square forces distributed triples before affine normalization.
The resulting sector and mesh patterns exhaust the ten rows of
`SQUARE_QUADRILATERAL_THREE.md`.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SquareQuadrilateralThree

open QuadrilateralThree
open Heilbronn.Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)
open Heilbronn.Nine.CornerFamilies (MeshLabelled)

private theorem row_same {z : ℕ → ℝ} (h : Placement .same z .square) : False := by
  obtain ⟨σ, hm⟩ := mesh_labels h (h.magnitude_pos 7 (by decide) (by decide))
  obtain ⟨z', h', h0, h2, h3, he⟩ := relabel_placement h σ (fun i => by fin_cases i <;> rfl)
  apply rowS_geometry h'
  rw [h0, h2, h3]
  change MeshLabelled _ _ _ (free .same z' 0) (free .same z' 1) (free .same z' 2)
  simpa only [he] using hm

private theorem row_adjacent {z : ℕ → ℝ} (h : Placement .adjacent z .square) : False := by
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
    have hm' : MeshLabelled (config .adjacent z' 0) (config .adjacent z' 2)
        (config .adjacent z' 3) (free .adjacent z' 0) (free .adjacent z' 2)
        (free .adjacent z' 1) := by
      rw [ha, hc, hd]
      simpa only [he, h0, h1, h2] using hm
    rcases lt_or_gt_of_ne (clearance_ne h'.clearance 1 4 5 (by decide) (by decide) (by decide)) with hm | hp
    · exact rowA2M_geometry h' hm' hm
    · exact rowA2P_geometry h' hm' hp
  · obtain ⟨z', h', ha, hc, hd, he⟩ := relabel_placement h σ (adjacent_sector_perm σ hz)
    apply rowA3_geometry h'
    rw [ha, hc, hd]
    change MeshLabelled _ _ _ (free .adjacent z' 0) (free .adjacent z' 1) (free .adjacent z' 2)
    simpa only [he] using hm

/-- In the unit square, a convex quadrilateral containing three further points
at competitive clearance has doubled area greater than `93/91`. -/
theorem area_gt {A B C D P Q R : Point} (hq : ConvexQuad A B C D)
    (hP : InQuad P A B C D) (hQ : InQuad Q A B C D) (hR : InQuad R A B C D)
    (hSq : ∀ i : Fin 7, (![A, B, C, D, P, Q, R] : Fin 7 → Point) i ∈ unitSquare)
    (hmin : (93 / 2000 : ℝ) ≤ minTriangleArea ![A, B, C, D, P, Q, R]) :
    (93 / 91 : ℝ) < 2 * quadArea A B C D := by
  by_contra! harea
  have hscaled : Threshold.square.real * quadArea A B C D ≤
      minTriangleArea ![A, B, C, D, P, Q, R] := by
    norm_num [Threshold.real]
    linarith only [hmin, harea]
  obtain ⟨a, b, X, hraw⟩ := exists_rawPlacement_at .square hq hP hQ hR hscaled
    (fun _ => distributedTriples_of_square hSq hmin)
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

/-- A quadrilateral of doubled area at most `93/91` in the square
has capacity two at the competitive threshold. -/
theorem minTriangleArea_lt_threshold {A B C D P Q R : Point} (h : ConvexQuad A B C D)
    (hP : InQuad P A B C D) (hQ : InQuad Q A B C D) (hR : InQuad R A B C D)
    (hSq : ∀ i : Fin 7, (![A, B, C, D, P, Q, R] : Fin 7 → Point) i ∈ unitSquare)
    (harea : 2 * quadArea A B C D ≤ 93 / 91) :
    minTriangleArea ![A, B, C, D, P, Q, R] < 93 / 2000 := by
  by_contra! hmin
  exact (not_lt_of_ge harea) (area_gt h hP hQ hR hSq hmin)

end Heilbronn.Ten.SquareQuadrilateralThree
