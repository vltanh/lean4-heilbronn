module

public import Heilbronn.Common.Config
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A positive stress and negative curvature imply local rigidity

This is the compactness argument in §1 of `n10/hand/LOCAL_RIGIDITY.md`.
-/

@[expose] public section

namespace Heilbronn.Ten.LocalRigidity

open Filter Metric
open scoped Topology

section

variable {V I B : Type*} [Fintype I] [Fintype B]

/-- A positive stress forces the gradients and active boundary normals to vanish on
any direction where they are all nonnegative. -/
theorem stress_kernel {J : I → V → ℝ} {N : B → V → ℝ} {lam : I → ℝ} {μ : B → ℝ}
    (hlam : ∀ i, 0 < lam i) (hμ : ∀ b, 0 < μ b) {d : V}
    (hst : ∑ i, lam i * J i d + ∑ b, μ b * N b d = 0)
    (hJ : ∀ i, 0 ≤ J i d) (hN : ∀ b, 0 ≤ N b d) :
    (∀ i, J i d = 0) ∧ (∀ b, N b d = 0) := by
  have hA : 0 ≤ ∑ i, lam i * J i d := Finset.sum_nonneg fun i _ => mul_nonneg (hlam i).le (hJ i)
  have hB : 0 ≤ ∑ b, μ b * N b d := Finset.sum_nonneg fun b _ => mul_nonneg (hμ b).le (hN b)
  have hA0 := (Finset.sum_eq_zero_iff_of_nonneg
    fun i _ => mul_nonneg (hlam i).le (hJ i)).1 (by linarith)
  have hB0 := (Finset.sum_eq_zero_iff_of_nonneg
    fun b _ => mul_nonneg (hμ b).le (hN b)).1 (by linarith)
  exact ⟨fun i => (mul_eq_zero.1 (hA0 i (Finset.mem_univ i))).resolve_left (hlam i).ne',
    fun b => (mul_eq_zero.1 (hB0 b (Finset.mem_univ b))).resolve_left (hμ b).ne'⟩

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

/-- All sufficiently small nonzero feasible displacements decrease at least one
active inequality if the stressed quadratic remainder is strictly negative in
every common kernel direction of unit norm. -/
theorem exists_pos_radius_of_stress {J q : I → V → ℝ} {N : B → V → ℝ}
    {lam : I → ℝ} {μ : B → ℝ}
    (hJc : ∀ i, Continuous (J i)) (hqc : ∀ i, Continuous (q i))
    (hNc : ∀ b, Continuous (N b))
    (hJs : ∀ i t d, J i (t • d) = t * J i d)
    (hqs : ∀ i t d, q i (t • d) = t ^ 2 * q i d)
    (hNs : ∀ b t d, N b (t • d) = t * N b d)
    (hlam : ∀ i, 0 < lam i) (hμ : ∀ b, 0 < μ b)
    (hst : ∀ d, ∑ i, lam i * J i d + ∑ b, μ b * N b d = 0)
    (hcurv : ∀ u : V, ‖u‖ = 1 → (∀ i, J i u = 0) → (∀ b, N b u = 0) →
      ∑ i, lam i * q i u < 0) :
    ∃ ε > 0, ∀ d : V, d ≠ 0 → ‖d‖ < ε → (∀ b, 0 ≤ N b d) →
      ∃ i, J i d + q i d < 0 := by
  by_contra! h
  choose d hd hdt hdN hdJ using fun k : ℕ =>
    h (1 / ((k : ℝ) + 1)) (by positivity)
  let t (k : ℕ) := ‖d k‖
  have ht (k : ℕ) : 0 < t k := norm_pos_iff.2 (hd k)
  have htz : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun k => (ht k).le) (fun k => (hdt k).le)
  let u (k : ℕ) : V := (t k)⁻¹ • d k
  have hu (k : ℕ) : u k ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, show u k = (t k)⁻¹ • d k from rfl,
      norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (ht k)]
    exact inv_mul_cancel₀ (ht k).ne'
  obtain ⟨v, hv, φ, hφ, huv⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq hu
  have heq (k : ℕ) : d k = t k • u k := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ (ht k).ne', one_smul]
  have huN (k : ℕ) (b : B) : 0 ≤ N b (u k) := by
    have hk := hdN k b
    rw [heq, hNs] at hk
    exact nonneg_of_mul_nonneg_right hk (ht k)
  have huJ (k : ℕ) (i : I) : 0 ≤ J i (u k) + t k * q i (u k) := by
    have hk := hdJ k i
    rw [heq, hJs, hqs, pow_two, mul_assoc, ← mul_add] at hk
    exact nonneg_of_mul_nonneg_right hk (ht k)
  have hvN (b : B) : 0 ≤ N b v := by
    exact ge_of_tendsto' ((hNc b).continuousAt.tendsto.comp huv) fun k => huN (φ k) b
  have hvJ (i : I) : 0 ≤ J i v := by
    have hlim := ((hJc i).continuousAt.tendsto.comp huv).add
      ((htz.comp hφ.tendsto_atTop).mul ((hqc i).continuousAt.tendsto.comp huv))
    rw [zero_mul, add_zero] at hlim
    exact ge_of_tendsto' hlim fun k => huJ (φ k) i
  obtain ⟨hJ0, hN0⟩ := stress_kernel hlam hμ (hst v) hvJ hvN
  have hq_nonneg (k : ℕ) : 0 ≤ ∑ i, lam i * q i (u k) := by
    have hs : 0 ≤ ∑ i, lam i * (J i (u k) + t k * q i (u k)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hlam i).le (huJ k i)
    have hn : 0 ≤ ∑ b, μ b * N b (u k) :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hμ b).le (huN k b)
    simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (lam _) (t k),
      ← Finset.mul_sum] at hs
    apply nonneg_of_mul_nonneg_right _ (ht k)
    linarith [hst (u k)]
  have hqc' : Continuous fun v : V => ∑ i, lam i * q i v :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (hqc i)
  have hlim : 0 ≤ ∑ i, lam i * q i v :=
    ge_of_tendsto' (hqc'.continuousAt.tendsto.comp huv) fun k => hq_nonneg (φ k)
  exact (not_lt_of_ge hlim) (hcurv v (mem_sphere_zero_iff_norm.1 hv) hJ0 hN0)

end

end Heilbronn.Ten.LocalRigidity
