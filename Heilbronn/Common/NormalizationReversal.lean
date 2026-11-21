module

public import Heilbronn.Common.Normalization
public import Heilbronn.Common.Optimum

/-!
# Reversing a normalization at a locally isolated model

The shear segment is feasible and has constant least area. Applying the
endpoint's symmetry and relabelling transports the segment to the model,
where local isolation forces the shear to be constant.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Normalization

variable {n : ℕ} {M : Fin n → Point}

/-- In a neighborhood of the model, every other feasible configuration has smaller least area. -/
def LocallyIsolated (M : Fin n → Point) : Prop :=
  ∃ ε > 0, ∀ P : Fin n → Point, (∀ i, P i ∈ unitSquare) →
    dist P M ≤ ε → minTriangleArea M ≤ minTriangleArea P → P = M

/-- Optimality is invariant under relabelling. -/
theorem congruent_of_perm {P : Fin n → Point} (σ : Equiv.Perm (Fin n))
    (h : Congruent (P ∘ σ) M) : Congruent P M := by
  obtain ⟨g, τ, hτ⟩ := h
  exact ⟨g, σ * τ, fun i => hτ i⟩

/-- Optimality is invariant under the symmetries of the square. -/
theorem congruent_of_symm {P : Fin n → Point} (g : SquareSymmetry)
    (h : Congruent (g.apply ∘ P) M) : Congruent P M := by
  obtain ⟨k, τ, hτ⟩ := h
  refine ⟨symComp (symInv g) k, τ, fun i => ?_⟩
  rw [symComp_apply, ← hτ i]
  exact (symInv_apply_apply g _).symm

/-- An area-preserving segment with feasible endpoints can reach a locally isolated
model only when both endpoints are congruent to the model. -/
theorem congruent_of_segment {P : Fin n → Point} (hM : LocallyIsolated M) (hP : ∀ i, P i ∈ unitSquare)
    (v : Fin n → Point) (hv : ∀ i, P i + v i ∈ unitSquare)
    (harea : ∀ s : ℝ, minTriangleArea (fun i => P i + s • v i) = minTriangleArea P)
    (hopt : Congruent (fun i => P i + v i) M) : Congruent P M := by
  obtain ⟨g, σ, hσ⟩ := hopt
  obtain ⟨ε, hε, hloc⟩ := hM
  have hA : minTriangleArea P = minTriangleArea M := by
    rw [← harea 1]
    simpa only [one_smul] using (show Congruent (fun i => P i + v i) M from ⟨g, σ, hσ⟩).minTriangleArea_eq
  obtain ⟨R, hR⟩ : ∃ R : ℝ → Fin n → Point,
      R = fun s i => (symInv g).apply (P (σ i) + s • v (σ i)) := ⟨_, rfl⟩
  have hR1 : R 1 = M := by
    funext i
    have h := hσ i
    simp only at h
    simp only [hR, one_smul]
    rw [h]
    exact symInv_apply_apply g _
  have hcont : Continuous R := by
    rw [hR]
    refine continuous_pi fun i => (continuous_symm_apply _).comp ?_
    exact continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨δ, hδ, hδR⟩ := Metric.continuousAt_iff.1 hcont.continuousAt ε hε
  have hm0 : 0 < min δ 1 := lt_min hδ one_pos
  have hm1 : min δ 1 ≤ 1 := min_le_right _ _
  have hmδ : min δ 1 ≤ δ := min_le_left _ _
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 - min δ 1 / 2 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s < 1 := by linarith
  have hds : dist s 1 < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hclose : dist (R s) M ≤ ε := by
    rw [← hR1]; exact (hδR hds).le
  have hRs : ∀ i, R s i ∈ unitSquare := fun i => by
    rw [hR]
    apply SquareSymmetry.apply_mem
    obtain ⟨a1, a2, a3, a4⟩ := hP (σ i)
    obtain ⟨b1, b2, b3, b4⟩ := hv (σ i)
    simp only [Prod.fst_add, Prod.snd_add] at b1 b2 b3 b4
    have hs1' : 0 ≤ 1 - s := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · nlinarith [mul_nonneg hs1' a1, mul_nonneg hs0 b1]
    · nlinarith [mul_le_mul_of_nonneg_left a2 hs1', mul_le_mul_of_nonneg_left b2 hs0]
    · nlinarith [mul_nonneg hs1' a3, mul_nonneg hs0 b3]
    · nlinarith [mul_le_mul_of_nonneg_left a4 hs1', mul_le_mul_of_nonneg_left b4 hs0]
  have hminR : minTriangleArea (R s) = minTriangleArea M := by
    have e : R s = (symInv g).apply ∘ (fun i => P i + s • v i) ∘ σ := by rw [hR]; rfl
    rw [e, SquareSymmetry.minTriangleArea_comp, minTriangleArea_comp_perm, harea s, hA]
  have hRsM := hloc (R s) hRs hclose hminR.ge
  rw [← hR1] at hRsM
  have hv0 : ∀ j, v j = 0 := by
    intro j
    obtain ⟨i, rfl⟩ := σ.surjective j
    have h := congrFun hRsM i
    simp only [hR, one_smul] at h
    have h' := congrArg g.apply h
    rw [apply_symInv_apply, apply_symInv_apply] at h'
    have h1 : s • v (σ i) = v (σ i) := add_left_cancel h'
    have h2 : (1 - s) • v (σ i) = 0 := by rw [sub_smul, one_smul, h1, sub_self]
    exact (smul_eq_zero.1 h2).resolve_left (by linarith)
  exact ⟨g, σ, fun i => by simpa only [hv0, add_zero] using hσ i⟩

theorem congruent_of_shearX {P : Fin n → Point} (hM : LocallyIsolated M)
    (hP : ∀ i, P i ∈ unitSquare) {t ℓ : ℝ}
    (hQ : ∀ i, shearX t ℓ (P i) ∈ unitSquare) (hopt : Congruent (shearX t ℓ ∘ P) M) :
    Congruent P M := by
  have e : ∀ s : ℝ, (fun i => P i + s • ((t * ((P i).2 - ℓ), 0) : Point)) =
      shearX (s * t) ℓ ∘ P := fun s => by
    funext i; ext <;> simp [shearX]; ring
  have e1 : ∀ i, P i + ((t * ((P i).2 - ℓ), 0) : Point) = shearX t ℓ (P i) := fun i => by
    ext <;> simp [shearX]
  refine congruent_of_segment hM hP (fun i => (t * ((P i).2 - ℓ), 0)) (fun i => ?_) (fun s => ?_) ?_
  · rw [e1]; exact hQ i
  · rw [e s, minTriangleArea_shearX]
  · rw [show (fun i => P i + ((t * ((P i).2 - ℓ), 0) : Point)) = shearX t ℓ ∘ P from funext e1]
    exact hopt

theorem congruent_of_shearY {P : Fin n → Point} (hM : LocallyIsolated M)
    (hP : ∀ i, P i ∈ unitSquare) {t ℓ : ℝ}
    (hQ : ∀ i, shearY t ℓ (P i) ∈ unitSquare) (hopt : Congruent (shearY t ℓ ∘ P) M) :
    Congruent P M := by
  have e : ∀ s : ℝ, (fun i => P i + s • ((0, t * ((P i).1 - ℓ)) : Point)) =
      shearY (s * t) ℓ ∘ P := fun s => by
    funext i; ext <;> simp [shearY]; ring
  have e1 : ∀ i, P i + ((0, t * ((P i).1 - ℓ)) : Point) = shearY t ℓ (P i) := fun i => by
    ext <;> simp [shearY]
  refine congruent_of_segment hM hP (fun i => (0, t * ((P i).1 - ℓ))) (fun i => ?_) (fun s => ?_) ?_
  · rw [e1]; exact hQ i
  · rw [e s, minTriangleArea_shearY]
  · rw [show (fun i => P i + ((0, t * ((P i).1 - ℓ)) : Point)) = shearY t ℓ ∘ P from funext e1]
    exact hopt

/-- One normalization step transfers optimality backwards. -/
theorem congruent_of_normStep {P P' : Fin n → Point} (hM : LocallyIsolated M)
    (h : NormStep P P') (hopt : Congruent P' M) :
    Congruent P M := by
  cases h with
  | xShear t ℓ hP hQ => exact congruent_of_shearX hM hP hQ hopt
  | yShear t ℓ hP hQ => exact congruent_of_shearY hM hP hQ hopt
  | symmetry g => exact congruent_of_symm g hopt
  | relabel σ => exact congruent_of_perm σ hopt

/-- A finite normalization ending at a configuration congruent to a locally
isolated model starts at a configuration congruent to the same model. This
is the normalization reversal of `n10/hand/NORMALIZATION.md`, §8. -/
theorem congruent_of_normalizes {P Q : Fin n → Point} (hM : LocallyIsolated M)
    (hPQ : Normalizes P Q) (hQ : Congruent Q M) :
    Congruent P M := by
  induction hPQ using Relation.ReflTransGen.head_induction_on with
  | refl => exact hQ
  | head hstep _ ih => exact congruent_of_normStep hM hstep ih

end Heilbronn.Normalization
