module

public import Heilbronn.Common.Basic
public import Heilbronn.Ten.Construction.Parameters
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Scalar envelopes for the eight-contact sign chamber

Sections 4 and 5 of `n10/hand/ASYMMETRIC_SIGN_CHAMBER.md`. The two area
inequalities restrict a clearance through the same numerator with different
denominators. The first branch increases up to the crossing and the second
decreases afterwards. The resulting one-variable bound peaks at the cubic root.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary

/-- The reciprocal-clearance factor in the oblique triangle bounds. -/
def clearanceFactor (M : ℝ) : ℝ := (1 + 3 * M) / (1 - M)

/-- The envelope after optimizing the ratio of contact offsets to displacement. -/
def envelope (M m : ℝ) : ℝ :=
  (1 - M) * (2 * M + m * (1 + M)) / (4 * (1 + 3 * M))

/-- The diagonal envelope in the coordinate `t = (1 - M) / 2`. -/
def diagonalEnvelope (t : ℝ) : ℝ := t * (1 - t / 2) * (1 - 2 * t) / (2 - 3 * t)

private theorem clearanceFactor_pos {M : ℝ} (hM : 0 < M) (hM' : M < 1) :
    0 < clearanceFactor M := by
  unfold clearanceFactor
  exact div_pos (by linarith) (by linarith)

theorem small_displacement {M m k s : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hM : M ≤ 1 / 10) (hk : 0 < k)
    (h : s * clearanceFactor M ≤ (M + m) / 2 - k * M * m) :
    s < 9 / 130 := by
  have hM0 := hm.trans_le hmM
  have hM1 : M < 1 := by linarith
  have hs : s < M / clearanceFactor M := by
    apply (lt_div_iff₀ (clearanceFactor_pos hM0 hM1)).2
    nlinarith only [h, hmM, mul_pos (mul_pos hk hM0) hm]
  apply hs.trans_le
  have hed : M / clearanceFactor M = M * (1 - M) / (1 + 3 * M) := by
    unfold clearanceFactor
    field_simp
  rw [hed, div_le_iff₀ (show 0 < 1 + 3 * M by linarith)]
  nlinarith only [mul_nonneg (show 0 ≤ 1 / 10 - M by linarith)
    (show 0 ≤ 9 / 13 - M by linarith)]

/-- Sections 4, (7)–(10). Equality in the first envelope forces the ratio to be the
crossing of the two scalar bounds. -/
theorem le_envelope {M m k s : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hM : 1 / 10 ≤ M) (hM' : M < 1) (hk : 0 < k)
    (hcap : s * (1 + k) ≤ k * ((M + m) / 2 - k * M * m))
    (hoblique : s * clearanceFactor M ≤ (M + m) / 2 - k * M * m) :
    s ≤ envelope M m ∧ (s = envelope M m → k = (1 - M) / (4 * M)) := by
  let D := (M + m) / 2
  let C := M * m
  let k₀ := (1 - M) / (4 * M)
  have hM0 : 0 < M := by linarith
  have hC : 0 < C := mul_pos hM0 hm
  have hk₀ : 0 < k₀ := div_pos (by linarith) (by positivity)
  have henv : (D - k₀ * C) / clearanceFactor M = envelope M m := by
    unfold D C k₀ clearanceFactor envelope
    field_simp
    ring
  have hbranch : k₀ * (D - k₀ * C) / (1 + k₀) = envelope M m := by
    have heq : k₀ / (1 + k₀) = 1 / clearanceFactor M := by
      have hd : 1 + k₀ ≠ 0 := by positivity
      unfold k₀ clearanceFactor at *
      field_simp
      ring
    calc
      k₀ * (D - k₀ * C) / (1 + k₀) = (D - k₀ * C) * (k₀ / (1 + k₀)) := by ring
      _ = (D - k₀ * C) / clearanceFactor M := by rw [heq]; ring
      _ = envelope M m := henv
  have hright (h : k₀ < k) : s < envelope M m := by
    rw [← henv]
    apply (lt_div_iff₀ (clearanceFactor_pos hM0 hM')).2
    calc
      s * clearanceFactor M ≤ D - k * C := by simpa only [C, mul_assoc] using hoblique
      _ < D - k₀ * C := sub_lt_sub_left (mul_lt_mul_of_pos_right h hC) _
  have hleft (h : k < k₀) : s < envelope M m := by
    have hp : 0 < D - C * k₀ * (k₀ + 2) := by
      have he : m - C * k₀ * (k₀ + 2) = m * (7 * M^2 + 10 * M - 1) / (16 * M) := by
        unfold C k₀
        field_simp
        ring
      have hpoly : 0 < 7 * M^2 + 10 * M - 1 := by
        nlinarith only [hM, show 0 < M^2 from sq_pos_of_pos hM0]
      have : 0 < m - C * k₀ * (k₀ + 2) := by rw [he]; positivity
      dsimp [D]
      linarith
    have hc : k + k₀ + k * k₀ < k₀ * (k₀ + 2) := by
      nlinarith only [h, mul_pos (sub_pos.mpr h) hk₀]
    have hpos : 0 < D - C * (k + k₀ + k * k₀) := by
      have hh := mul_lt_mul_of_pos_left hc hC
      linarith only [hp, hh]
    have hb : k * (D - k * C) / (1 + k) < k₀ * (D - k₀ * C) / (1 + k₀) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      have he :
          k₀ * (D - k₀ * C) * (1 + k) - k * (D - k * C) * (1 + k₀) =
            (k₀ - k) * (D - C * (k + k₀ + k * k₀)) := by ring
      linarith only [he, mul_pos (sub_pos.mpr h) hpos]
    rw [← hbranch]
    apply lt_of_le_of_lt _ hb
    apply (le_div_iff₀ (by positivity)).2
    simpa only [C, mul_assoc] using hcap
  rcases lt_trichotomy k k₀ with h | h | h
  · exact ⟨(hleft h).le, fun he => ((hleft h).ne he).elim⟩
  · refine ⟨?_, fun _ => h⟩
    rw [← henv]
    apply (le_div_iff₀ (clearanceFactor_pos hM0 hM')).2
    simpa only [C, mul_assoc, h] using hoblique
  · exact ⟨(hright h).le, fun he => ((hright h).ne he).elim⟩

/-- The diagonal is the unique maximum of the envelope at fixed maximum displacement. -/
theorem envelope_le_diagonal {M m : ℝ} (hM : 0 < M) (hM' : M < 1) (hm : m ≤ M) :
    envelope M m ≤ diagonalEnvelope ((1 - M) / 2) ∧
      (envelope M m = diagonalEnvelope ((1 - M) / 2) → m = M) := by
  have hdiag : envelope M M = diagonalEnvelope ((1 - M) / 2) := by
    have hden : 1 + 3 * M ≠ 0 := by linarith
    unfold envelope diagonalEnvelope
    rw [show 2 - 3 * ((1 - M) / 2) = (1 + 3 * M) / 2 by ring]
    field_simp
    ring
  rw [← hdiag]
  have hdiff : envelope M M - envelope M m =
      (1 - M) * (M - m) * (1 + M) / (4 * (1 + 3 * M)) := by
    unfold envelope
    ring
  have h1 : 0 < 1 - M := by linarith
  have h2 : 0 < 1 + M := by linarith
  have h3 : 0 < 4 * (1 + 3 * M) := by positivity
  refine ⟨?_, ?_⟩
  · have : 0 ≤ (1 - M) * (M - m) * (1 + M) / (4 * (1 + 3 * M)) :=
      div_nonneg (mul_nonneg (mul_nonneg h1.le (sub_nonneg.mpr hm)) h2.le) h3.le
    linarith only [hdiff, this]
  · intro he
    by_contra hne
    have : 0 < (1 - M) * (M - m) * (1 + M) / (4 * (1 + 3 * M)) :=
      div_pos (mul_pos (mul_pos h1 (sub_pos.mpr (lt_of_le_of_ne hm hne))) h2) h3
    linarith only [he, hdiff, this]

private theorem diagonalEnvelope_hasDerivAt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasDerivAt diagonalEnvelope (-f t / (2 * (2 - 3 * t)^2)) t := by
  have hn : 2 - 3 * t ≠ 0 := by have := ht.2; linarith
  unfold diagonalEnvelope f
  have hz := hasDerivAt_id t
  have h₁ := (hasDerivAt_const t (1 : ℝ)).sub (hz.div_const (2 : ℝ))
  have h₂ := (hasDerivAt_const t (1 : ℝ)).sub (hz.const_mul (2 : ℝ))
  have h₃ := (hasDerivAt_const t (2 : ℝ)).sub (hz.const_mul (3 : ℝ))
  convert ((hz.mul h₁).mul h₂).div h₃ hn using 1
  · rfl
  · simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
    field_simp
    ring

/-- Section 5. The diagonal envelope has a unique maximum at the root in `(0,1/2)`. -/
theorem diagonalEnvelope_le_root {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    diagonalEnvelope t ≤ 2 * Astar ∧ (diagonalEnvelope t = 2 * Astar → t = g) := by
  have hg : g ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨g_pos, by linarith [g_lt_third]⟩
  have hg₀ : g ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hg.1.le, hg.2.le⟩
  have hmono : StrictMonoOn f (Set.Icc (0 : ℝ) (1 / 2)) :=
    f_strictMono_left.mono (fun _ hu => Set.mem_Iic.mpr (by linarith [hu.2]))
  have hcont : ContinuousOn diagonalEnvelope (Set.Icc (0 : ℝ) (1 / 2)) :=
    fun _ hu => (diagonalEnvelope_hasDerivAt hu).continuousAt.continuousWithinAt
  have hleft : StrictMonoOn diagonalEnvelope (Set.Icc 0 g) := by
    have hsub : Set.Icc 0 g ⊆ Set.Icc 0 (1 / 2) := fun u hu => ⟨hu.1, hu.2.trans hg.2.le⟩
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (hcont.mono hsub)
    intro u hu
    rw [interior_Icc] at hu
    have hu₀ := hsub ⟨hu.1.le, hu.2.le⟩
    rw [(diagonalEnvelope_hasDerivAt hu₀).deriv]
    have := hmono hu₀ hg₀ hu.2
    rw [g_root] at this
    apply div_pos (neg_pos.mpr this)
    have hden : 0 < 2 - 3 * u := by linarith [hu₀.2]
    positivity
  have hright : StrictAntiOn diagonalEnvelope (Set.Icc g (1 / 2)) := by
    have hsub : Set.Icc g (1 / 2) ⊆ Set.Icc 0 (1 / 2) := fun u hu => ⟨hg.1.le.trans hu.1, hu.2⟩
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (hcont.mono hsub)
    intro u hu
    rw [interior_Icc] at hu
    have hu₀ := hsub ⟨hu.1.le, hu.2.le⟩
    rw [(diagonalEnvelope_hasDerivAt hu₀).deriv]
    have := hmono hg₀ hu₀ hu.1
    rw [g_root] at this
    apply div_neg_of_neg_of_pos (neg_lt_zero.mpr this)
    have hden : 0 < 2 - 3 * u := by linarith [hu₀.2]
    positivity
  have he : diagonalEnvelope g = 2 * Astar := by
    unfold diagonalEnvelope Astar
    apply (div_eq_iff (show 2 - 3 * g ≠ 0 by have := hg.2; linarith)).2
    have hprod := congrArg (fun u : ℝ => -g / 4 * u) g_root
    unfold f at hprod
    linear_combination hprod
  rw [← he]
  rcases lt_trichotomy t g with h | rfl | h
  · have hlt := hleft (show t ∈ Set.Icc 0 g from ⟨ht.1, h.le⟩)
      (show g ∈ Set.Icc 0 g from ⟨hg.1.le, le_rfl⟩) h
    exact ⟨hlt.le, fun h' => (hlt.ne h').elim⟩
  · exact ⟨le_rfl, fun _ => rfl⟩
  · have hlt := hright (show g ∈ Set.Icc g (1 / 2) from ⟨le_rfl, hg.2.le⟩)
      (show t ∈ Set.Icc g (1 / 2) from ⟨h.le, ht.2⟩) h
    exact ⟨hlt.le, fun h' => (hlt.ne h').elim⟩

end Heilbronn.Ten.EightBoundary
