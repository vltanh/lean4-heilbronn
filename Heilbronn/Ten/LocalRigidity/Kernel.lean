module

public import Heilbronn.Ten.LocalRigidity.Algebra

/-!
# The one-dimensional kernel and its curvature

Sections 3–4 of `n10/hand/LOCAL_RIGIDITY.md`. The two symmetries act on displacements
by permuting labels and applying their linear parts. The joint projections give four
three-variable systems, three with zero kernel and one with a one-dimensional kernel.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.LocalRigidity
open Construction

private def swapLabels : Fin 10 → Fin 10 := ![1, 0, 7, 6, 5, 4, 3, 2, 8, 9]
private def rotateLabels : Fin 10 → Fin 10 := ![4, 5, 6, 7, 0, 1, 2, 3, 9, 8]

private def swapD (d : Fin 10 → Point) (i : Fin 10) : Point := (d (swapLabels i)).swap
private def rotateD (d : Fin 10 → Point) (i : Fin 10) : Point := -d (rotateLabels i)

private def swapTriangles : Fin 16 → Fin 16 :=
  ![1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 11, 10, 13, 12, 15, 14]
private def rotateTriangles : Fin 16 → Fin 16 :=
  ![3, 2, 1, 0, 5, 4, 7, 6, 10, 11, 8, 9, 14, 15, 12, 13]

private def swapNormals : Fin 8 → Fin 8 := ![1, 0, 7, 6, 5, 4, 3, 2]
private def rotateNormals : Fin 8 → Fin 8 := ![4, 5, 6, 7, 0, 1, 2, 3]

private theorem activeGrad_swapD (d : Fin 10 → Point) (i : Fin 16) :
    activeGrad i (swapD d) = activeGrad (swapTriangles i) d := by
  fin_cases i <;>
    simp [activeGrad, sareaDeriv, activeTriangles, swapD, swapLabels, swapTriangles,
      optimalConfiguration] <;> ring

private theorem activeGrad_rotateD (d : Fin 10 → Point) (i : Fin 16) :
    activeGrad i (rotateD d) = activeGrad (rotateTriangles i) d := by
  fin_cases i <;>
    simp [activeGrad, sareaDeriv, activeTriangles, rotateD, rotateLabels, rotateTriangles,
      optimalConfiguration] <;> ring

private theorem normalComp_swapD (d : Fin 10 → Point) (i : Fin 8) :
    normalComp i (swapD d) = normalComp (swapNormals i) d := by
  fin_cases i <;> simp [normalComp, inwardNormal, swapD, swapLabels, swapNormals]

private theorem normalComp_rotateD (d : Fin 10 → Point) (i : Fin 8) :
    normalComp i (rotateD d) = normalComp (rotateNormals i) d := by
  fin_cases i <;> simp [normalComp, inwardNormal, rotateD, rotateLabels, rotateNormals]

private def CommonKernel (d : Fin 10 → Point) : Prop :=
  (∀ i, activeGrad i d = 0) ∧ (∀ i, normalComp i d = 0)

private theorem CommonKernel.swap {d : Fin 10 → Point} (h : CommonKernel d) :
    CommonKernel (swapD d) :=
  ⟨fun i => (activeGrad_swapD d i).trans (h.1 _),
    fun i => (normalComp_swapD d i).trans (h.2 _)⟩

private theorem CommonKernel.rotate {d : Fin 10 → Point} (h : CommonKernel d) :
    CommonKernel (rotateD d) :=
  ⟨fun i => (activeGrad_rotateD d i).trans (h.1 _),
    fun i => (normalComp_rotateD d i).trans (h.2 _)⟩

private theorem CommonKernel.add {d e : Fin 10 → Point} (hd : CommonKernel d)
    (he : CommonKernel e) : CommonKernel (d + e) :=
  ⟨fun i => by rw [activeGrad_add, hd.1, he.1, add_zero],
    fun i => by rw [normalComp_add, hd.2, he.2, add_zero]⟩

private theorem CommonKernel.smul {d : Fin 10 → Point} (hd : CommonKernel d) (t : ℝ) :
    CommonKernel (t • d) :=
  ⟨fun i => by rw [activeGrad_smul, hd.1, mul_zero],
    fun i => by rw [normalComp_smul, hd.2, mul_zero]⟩

/-- The joint projection `(1 + σ S)(1 + τ R) / 4`. -/
private def project (σ τ : ℝ) (d : Fin 10 → Point) : Fin 10 → Point :=
  (1 / 4 : ℝ) • (d + σ • swapD d + τ • rotateD d + (σ * τ) • swapD (rotateD d))

private theorem CommonKernel.project {d : Fin 10 → Point} (hd : CommonKernel d)
    (σ τ : ℝ) : CommonKernel (project σ τ d) :=
  (((hd.add (hd.swap.smul σ)).add (hd.rotate.smul τ)).add
    (hd.rotate.swap.smul (σ * τ))).smul (1 / 4)

private theorem project_sum (d : Fin 10 → Point) :
    project 1 1 d + project 1 (-1) d + project (-1) 1 d + project (-1) (-1) d = d := by
  funext i
  refine Prod.ext ?_ ?_ <;>
    simp only [project, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- The coordinates of a displacement in the joint (σ, τ) sector. -/
def sector (σ τ α γ u : ℝ) : Fin 10 → Point :=
  ![(0, α), (σ * α, 0), (γ, 0), (0, -τ * σ * γ), (0, -τ * α),
    (-τ * σ * α, 0), (-τ * γ, 0), (0, σ * γ), (u, σ * u), (-τ * u, -τ * σ * u)]

set_option maxHeartbeats 1000000 in
private theorem project_eq_sector {d : Fin 10 → Point} (hd : CommonKernel d) {σ τ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    project σ τ d = sector σ τ ((project σ τ d 0).2) ((project σ τ d 2).1)
      ((project σ τ d 8).1) := by
  have n0 := hd.2 0
  have n1 := hd.2 1
  have n2 := hd.2 2
  have n3 := hd.2 3
  have n4 := hd.2 4
  have n5 := hd.2 5
  have n6 := hd.2 6
  have n7 := hd.2 7
  simp [normalComp, inwardNormal] at n0 n1 n2 n3 n4 n5 n6 n7
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
    funext i <;> fin_cases i <;> refine Prod.ext ?_ ?_ <;>
    simp [project, sector, swapD, rotateD, swapLabels, rotateLabels, n0, n1, n2, n3, n4,
      n5, n6, n7] <;> ring

/-- The spanning displacement displayed in the hand proof. -/
def kernelDirection : Fin 10 → Point :=
  sector 1 1 (2 * (1 - g)) (-1 / 2) 1

theorem kernelDirection_ne_zero : kernelDirection ≠ 0 := by
  intro h
  have hO := congrArg (fun d : Fin 10 → Point => (d 8).1) h
  norm_num [kernelDirection, sector] at hO

private theorem kernelDirection_mem : CommonKernel kernelDirection := by
  constructor
  · intro i
    fin_cases i <;>
      simp [activeGrad, sareaDeriv, activeTriangles, kernelDirection, sector,
        optimalConfiguration, a] <;> ring
  · intro i
    fin_cases i <;> simp [normalComp, inwardNormal, kernelDirection, sector]

private theorem cancel {x y : ℝ} (hx : x ≠ 0) (hxy : x * y = 0) : y = 0 :=
  (mul_eq_zero.mp hxy).resolve_left hx

private theorem gne : g ≠ 0 := g_pos.ne'
private theorem two_g_ne : 1 - 2 * g ≠ 0 := by linarith [g_lt_third]
private theorem g_one_ne : 1 - g ≠ 0 := by linarith [g_lt_third]

private theorem sector_positive {α γ u : ℝ} (h : CommonKernel (sector 1 1 α γ u)) :
    sector 1 1 α γ u = u • kernelDirection := by
  have hA := h.1 4
  have hG := h.1 8
  simp [activeGrad, sareaDeriv, activeTriangles, sector, optimalConfiguration, a] at hA hG
  have hα : α = 2 * (1 - g) * u := by
    have hz := cancel two_g_ne
      (show (1 - 2 * g) * (α - 2 * (1 - g) * u) = 0 by linear_combination hA)
    linarith
  rw [hα] at hG
  have hγ : γ = -u / 2 := by
    have hz := cancel (mul_ne_zero gne g_one_ne)
      (show g * (1 - g) * (u + 2 * γ) = 0 by linear_combination -hG)
    linarith
  subst α γ
  funext i
  fin_cases i <;> refine Prod.ext ?_ ?_ <;> simp [kernelDirection, sector] <;> ring

private theorem sector_pos_neg {α γ u : ℝ} (h : CommonKernel (sector 1 (-1) α γ u)) :
    sector 1 (-1) α γ u = 0 := by
  have hA := h.1 4
  have hG := h.1 8
  have hO := h.1 12
  simp [activeGrad, sareaDeriv, activeTriangles, sector, optimalConfiguration, a] at hA hG hO
  have hα : α = 0 := cancel two_g_ne (by linear_combination hO)
  subst α
  have hu : u = 0 := by
    exact cancel (mul_ne_zero g_one_ne two_g_ne)
      (show (1 - g) * (1 - 2 * g) * u = 0 by linear_combination (-1 / 2 : ℝ) * hA)
  subst u
  have hγ : γ = 0 := by
    exact cancel (mul_ne_zero gne (show 3 - 2 * g ≠ 0 by linarith [g_lt_third]))
      (by linear_combination hG)
  subst γ
  funext i
  fin_cases i <;> simp [sector]

private theorem sector_neg_pos {α γ u : ℝ} (h : CommonKernel (sector (-1) 1 α γ u)) :
    sector (-1) 1 α γ u = 0 := by
  have hD := h.1 0
  have hA := h.1 4
  have hG := h.1 8
  simp [activeGrad, sareaDeriv, activeTriangles, sector, optimalConfiguration, a] at hD hA hG
  have hα : α = -2 * (3 - 2 * g) * γ := by
    have hz := cancel gne
      (show g * (α + 2 * (3 - 2 * g) * γ) = 0 by linear_combination -2 * hG)
    linarith
  subst α
  have hu : g * u = (1 - 2 * g) * γ := by
    have hz := cancel (show 3 - 2 * g ≠ 0 by linarith [g_lt_third])
      (show (3 - 2 * g) * (g * u - (1 - 2 * g) * γ) = 0 by linear_combination (1 / 2 : ℝ) * hA)
    linarith
  have hγ : γ = 0 := cancel (show 5 / 2 - 2 * g ≠ 0 by linarith [g_lt_third])
    (by linear_combination hD - (2 * g - 7 / 2) * hu)
  subst γ
  have hu0 : u = 0 := cancel gne (by linear_combination hu)
  subst u
  funext i
  fin_cases i <;> simp [sector]

private theorem sector_negative {α γ u : ℝ} (h : CommonKernel (sector (-1) (-1) α γ u)) :
    sector (-1) (-1) α γ u = 0 := by
  have hA := h.1 4
  have hG := h.1 8
  have hO := h.1 12
  simp [activeGrad, sareaDeriv, activeTriangles, sector, optimalConfiguration, a] at hA hG hO
  have hα : α = -2 * u := by
    have hz := cancel two_g_ne (show (1 - 2 * g) * (α + 2 * u) = 0 by linear_combination hO)
    linarith
  subst α
  have hu : u = 0 := cancel (mul_ne_zero g_one_ne two_g_ne)
    (show (1 - g) * (1 - 2 * g) * u = 0 by linear_combination (-1 / 2 : ℝ) * hA)
  subst u
  have hγ : γ = 0 := cancel (mul_ne_zero gne g_one_ne)
    (show g * (1 - g) * γ = 0 by linear_combination (1 / 2 : ℝ) * hG)
  subst γ
  funext i
  fin_cases i <;> simp [sector]

/-- Every displacement in the common kernel is a multiple of `kernelDirection`. -/
theorem kernel_eq_smul {d : Fin 10 → Point} (hJ : ∀ i, activeGrad i d = 0)
    (hN : ∀ i, normalComp i d = 0) :
    ∃ t : ℝ, d = t • kernelDirection := by
  have hd : CommonKernel d := ⟨hJ, hN⟩
  have hpp := project_eq_sector hd (Or.inl (rfl : (1 : ℝ) = 1)) (Or.inl (rfl : (1 : ℝ) = 1))
  have hpn := project_eq_sector hd (Or.inl (rfl : (1 : ℝ) = 1)) (Or.inr (rfl : (-1 : ℝ) = -1))
  have hnp := project_eq_sector hd (Or.inr (rfl : (-1 : ℝ) = -1)) (Or.inl (rfl : (1 : ℝ) = 1))
  have hnn := project_eq_sector hd (Or.inr (rfl : (-1 : ℝ) = -1)) (Or.inr (rfl : (-1 : ℝ) = -1))
  have h1 := sector_positive (hpp ▸ hd.project 1 1)
  have h2 := sector_pos_neg (hpn ▸ hd.project 1 (-1))
  have h3 := sector_neg_pos (hnp ▸ hd.project (-1) 1)
  have h4 := sector_negative (hnn ▸ hd.project (-1) (-1))
  exact ⟨(project 1 1 d 8).1, by
    calc
      d = project 1 1 d + project 1 (-1) d + project (-1) 1 d + project (-1) (-1) d :=
        (project_sum d).symm
      _ = _ := by
        conv_lhs => rw [hpp, hpn, hnp, hnn, h1, h2, h3, h4, add_zero, add_zero, add_zero]⟩

/-- The common kernel is precisely the line generated by `kernelDirection`. -/
theorem kernel_iff {d : Fin 10 → Point} :
    ((∀ i, activeGrad i d = 0) ∧ (∀ i, normalComp i d = 0)) ↔
      ∃ t : ℝ, d = t • kernelDirection :=
  ⟨fun h => kernel_eq_smul h.1 h.2, fun ⟨t, ht⟩ => ht ▸ kernelDirection_mem.smul t⟩

private theorem activeQuad_kernelDirection (i : Fin 16) :
    activeQuad i kernelDirection =
      ![3 / 4 - g, 3 / 4 - g, 3 / 4 - g, 3 / 4 - g,
        -2 * (1 - g), -2 * (1 - g), -2 * (1 - g), -2 * (1 - g),
        g / 2 - 5 / 8, g / 2 - 5 / 8, g / 2 - 5 / 8, g / 2 - 5 / 8,
        -2 * (1 - g), -2 * (1 - g), -2 * (1 - g), -2 * (1 - g)] i := by
  fin_cases i <;>
    simp [activeQuad, activeArea, activeTriangles, sarea, kernelDirection, sector] <;> ring

/-- The weighted quadratic remainder is strictly negative on the kernel generator. -/
theorem curvature_neg : ∑ i, stressWeight i * activeQuad i kernelDirection < 0 := by
  have heq : ∑ i, stressWeight i * activeQuad i kernelDirection =
      -54 * g ^ 2 + (195 / 2) * g - 36 := by
    rw [sum_fin16]
    simp [activeQuad_kernelDirection, stressWeight, L, M]
    have h := g_root
    unfold f at h
    linear_combination (-6 : ℝ) * h
  rw [heq]
  nlinarith [sq_nonneg g, g_lt_third]

/-- Every unit direction in the common kernel has negative stressed curvature. -/
theorem curvature_neg_of_kernel {d : Fin 10 → Point} (hd : ‖d‖ = 1)
    (hJ : ∀ i, activeGrad i d = 0) (hN : ∀ i, normalComp i d = 0) :
    ∑ i, stressWeight i * activeQuad i d < 0 := by
  obtain ⟨t, rfl⟩ := kernel_eq_smul hJ hN
  have ht : t ≠ 0 := by
    rintro rfl
    simp at hd
  simp only [activeQuad_smul, mul_left_comm (stressWeight _) (t ^ 2), ← Finset.mul_sum]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht) curvature_neg

end Heilbronn.Ten.LocalRigidity
