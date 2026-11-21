module

public import Heilbronn.Ten.Hulls.QuadrilateralThree.Sectors
public import Heilbronn.Ten.Hulls.DistributedMesh

/-! Mesh labels and relabeling in the normalized quadrilateral. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.QuadrilateralThree

open Heilbronn.Nine.CornerFamilies (Distributed MeshLabelled)

/-- The three interior points in the normalized configuration. -/
def free (p : Pattern) (z : ℕ → ℝ) : Fin 3 → Point := fun i => config p z (Fin.natAdd 4 i)

private theorem raw_of_placement {p : Pattern} {z : ℕ → ℝ} {t : Threshold} (h : Placement p z t) :
    RawPlacement (z 0) (z 1) (free p z) t := by
  have he : rawConfig (z 0) (z 1) (free p z) = config p z := by
    funext i
    fin_cases i <;> rfl
  refine ⟨he ▸ h.clearance, h.a_pos, h.a_lt_one, h.b_pos, h.b_lt_one, ?_, ?_⟩
  · intro i
    fin_cases i
    exacts [h.P_in, h.Q_in, h.R_in]
  · rw [he]
    exact h.square_distribution

private theorem free_sectors {p : Pattern} {z : ℕ → ℝ} {t : Threshold} (h : Placement p z t) (i : Fin 3) :
    sectorOf (free p z i) = sector p i := by
  have hx := h.magnitude_pos 2 (by decide) (by decide)
  have hy := h.magnitude_pos 3 (by decide) (by decide)
  have hu := h.magnitude_pos 4 (by decide) (by decide)
  have hv := h.magnitude_pos 5 (by decide) (by decide)
  have hr := h.magnitude_pos 6 (by decide) (by decide)
  have hw := h.magnitude_pos 7 (by decide) (by decide)
  fin_cases i <;> cases p <;>
    simp_all [free, sectorOf, sector, negative, config, hu.le, hr.le, hw.le]

/-- Label a distributed triple in the upper half by its seven-face mesh. -/
theorem mesh_labels {p : Pattern} {z : ℕ → ℝ} {t : Threshold} (h : Placement p z t)
    (hR : 0 < (config p z 6).2) :
    ∃ σ : Equiv.Perm (Fin 3),
      MeshLabelled (config p z 0) (config p z 2) (config p z 3)
        (free p z (σ 0)) (free p z (σ 1)) (free p z (σ 2)) := by
  let V := config p z
  let X := free p z
  have hdist : Distributed (V 0) (V 2) (V 3) (X 0) (X 1) (X 2) := h.distributed hR
  have hgp : 0 < minTriangleArea ![V 0, V 2, V 3, X 0, X 1, X 2] := by
    have hmin := min_sub h.clearance ![V 0, V 2, V 3, X 0, X 1, X 2] ![0, 2, 3, 4, 5, 6]
      (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
    exact t.half_pos.trans_le hmin
  have hpos : 0 < sarea (V 0) (V 2) (V 3) := by
    have e := (hull_determinants (p := p) (z := z)).2.2.1
    linarith only [e, h.b_lt_one]
  exact DistributedMesh.exists_labelled hpos hdist hgp

/-- Permuting points of the same sector preserves the normalized pattern. -/
theorem relabel_placement {p : Pattern} {z : ℕ → ℝ} {t : Threshold} (h : Placement p z t)
    (σ : Equiv.Perm (Fin 3)) (hσ : ∀ i, sector p (σ i) = sector p i) :
    ∃ z', Placement p z' t ∧
      config p z' 0 = config p z 0 ∧ config p z' 2 = config p z 2 ∧ config p z' 3 = config p z 3 ∧
      ∀ i, free p z' i = free p z (σ i) := by
  obtain ⟨z', hz', he⟩ := ((raw_of_placement h).perm σ).to_placement p
    (fun i => (free_sectors h (σ i)).trans (hσ i))
  refine ⟨z', hz', ?_, ?_, ?_, ?_⟩
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; rfl
  · intro i
    unfold free
    rw [he]
    exact Fin.append_right _ _ _

/-- In the adjacent pattern only the last point lies in a different sector. -/
theorem adjacent_sector_perm (σ : Equiv.Perm (Fin 3)) (hσ : σ 2 = 2) (i : Fin 3) :
    sector .adjacent (σ i) = sector .adjacent i := by
  have ht : ∀ τ : Equiv.Perm (Fin 3), τ 2 = 2 → ∀ j : Fin 3,
      sector .adjacent (τ j) = sector .adjacent j := by decide +kernel
  exact ht σ hσ i

end Heilbronn.Ten.QuadrilateralThree
