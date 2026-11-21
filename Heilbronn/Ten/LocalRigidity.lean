module

public import Heilbronn.Common.NormalizationReversal
public import Heilbronn.Ten.Construction
public import Heilbronn.Ten.LocalRigidity.Kernel
public import Heilbronn.Ten.LocalRigidity.Stress

/-!
# Strict local optimality of the ten-point construction

The positive stress, its one-dimensional kernel, and the negative curvature along
that kernel prove strict local optimality in the full configuration space. This
formalizes `n10/hand/LOCAL_RIGIDITY.md`.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten

open Construction LocalRigidity
open scoped Topology

private theorem activeArea_near_pos :
    ∃ ε > 0, ∀ P : Fin 10 → Point, dist P optimalConfiguration < ε →
      ∀ i, 0 < activeArea P i := by
  have h : ∀ᶠ P in 𝓝 optimalConfiguration, ∀ i, 0 < activeArea P i :=
    Filter.eventually_all.2 fun i =>
      continuousAt_const.eventually_lt (continuous_activeArea i).continuousAt
        (by rw [activeArea_optimal]; exact Astar_pos)
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨ε, hε, fun _ hP => hnear hP⟩

private theorem minTriangleArea_le_activeArea {P : Fin 10 → Point} (i : Fin 16)
    (hi : 0 < activeArea P i) : minTriangleArea P ≤ activeArea P i := by
  have habs : triangleArea (P (activeTriangles i).1) (P (activeTriangles i).2.1)
      (P (activeTriangles i).2.2) = activeArea P i := by
    have h := hi
    unfold activeArea at h
    rw [activeArea, triangleArea_eq, abs_of_pos (by linarith)]
  rw [← habs]
  exact minTriangleArea_le _ (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)

/-- Every distinct feasible labeled configuration sufficiently close to the construction
has least triangle area strictly below `Astar`. All twenty coordinates may vary. -/
theorem strict_local_max :
    ∃ ε > 0, ∀ P : Fin 10 → Point, (∀ i, P i ∈ unitSquare) →
      P ≠ optimalConfiguration → dist P optimalConfiguration < ε → minTriangleArea P < Astar := by
  obtain ⟨ε, hε, hnear⟩ := activeArea_near_pos
  obtain ⟨hl, hm⟩ := all_stress_weights_pos
  obtain ⟨δ, hδ, hdesc⟩ := exists_pos_radius_of_stress
    continuous_activeGrad continuous_activeQuad continuous_normalComp
    activeGrad_smul activeQuad_smul normalComp_smul hl hm stress_identity
    (fun _ hd hJ hN => curvature_neg_of_kernel hd hJ hN)
  refine ⟨min ε δ, lt_min hε hδ, fun P hP hne hd => ?_⟩
  let d := P - optimalConfiguration
  have d_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hdδ : ‖d‖ < δ := by rw [← dist_eq_norm]; exact hd.trans_le (min_le_right _ _)
  obtain ⟨i, hi⟩ := hdesc d d_ne hdδ (normalComp_nonneg hP)
  have heq : optimalConfiguration + d = P := add_sub_cancel _ _
  have hai : activeArea P i < Astar := by
    rw [← heq, activeArea_expansion]
    linarith
  exact (minTriangleArea_le_activeArea i (hnear P (hd.trans_le (min_le_left _ _)) i)).trans_lt hai

/-- Strict local optimality also holds around any square-symmetry image or relabeling. -/
theorem strict_local_max_of_congruent {M : Fin 10 → Point}
    (hM : Congruent M optimalConfiguration) :
    ∃ ε > 0, ∀ P : Fin 10 → Point, (∀ i, P i ∈ unitSquare) →
      P ≠ M → dist P M < ε → minTriangleArea P < Astar := by
  obtain ⟨g, σ, hσ⟩ := hM
  obtain ⟨δ, hδ, hloc⟩ := strict_local_max
  let T (P : Fin 10 → Point) : Fin 10 → Point := (Normalization.symInv g).apply ∘ P ∘ σ
  have hT : T M = optimalConfiguration := by
    funext i
    simp [T, hσ, Normalization.symInv_apply_apply]
  have hinj : Function.Injective T := by
    intro P Q h
    funext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    have hi := congrArg g.apply (congrFun h i)
    simpa [T, Normalization.apply_symInv_apply] using hi
  have hcont : Continuous T :=
    continuous_pi fun i => (Normalization.continuous_symm_apply _).comp (continuous_apply (σ i))
  obtain ⟨ε, hε, hεT⟩ := Metric.continuousAt_iff.1 hcont.continuousAt δ hδ
  refine ⟨ε, hε, fun P hP hPM hnear => ?_⟩
  have hi : T P ≠ optimalConfiguration := fun he => hPM (hinj (he.trans hT.symm))
  have hc : dist (T P) optimalConfiguration < δ := hT ▸ hεT hnear
  have hm := hloc (T P) (fun i => SquareSymmetry.apply_mem _ (hP _)) hi hc
  rwa [show T P = (Normalization.symInv g).apply ∘ (P ∘ σ) from rfl,
    SquareSymmetry.minTriangleArea_comp, minTriangleArea_comp_perm] at hm

/-- The ten-point model satisfies the local isolation premise for normalization reversal. -/
theorem optimalConfiguration_locallyIsolated : Normalization.LocallyIsolated optimalConfiguration := by
  obtain ⟨ε, hε, hnear⟩ := strict_local_max
  refine ⟨ε / 2, by positivity, fun P hP hd hm => ?_⟩
  by_contra hne
  have h := hnear P hP hne (hd.trans_lt (by linarith))
  rw [minTriangleArea_optimalConfiguration] at hm
  exact (not_lt_of_ge hm) h

end Heilbronn.Ten
