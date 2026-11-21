module

public import Heilbronn.Ten.Construction.Areas

/-!
# The active areas, boundary normals, and positive stress

The linear and quadratic terms in the active areas at the ten-point construction,
and the stress from §2 of `n10/hand/LOCAL_RIGIDITY.md`.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.LocalRigidity
open Construction

/-- The derivative of the doubled signed area `sarea p q r` in the direction `(dp,dq,dr)`. -/
def sareaDeriv (p q r dp dq dr : Point) : ℝ :=
  (dq.1 - dp.1) * (r.2 - p.2) + (q.1 - p.1) * (dr.2 - dp.2) -
    (dq.2 - dp.2) * (r.1 - p.1) - (q.2 - p.2) * (dr.1 - dp.1)

/-- The signed ordinary area with the orientation of the active triangle. -/
def activeArea (P : Fin 10 → Point) (i : Fin 16) : ℝ :=
  sarea (P (activeTriangles i).1) (P (activeTriangles i).2.1) (P (activeTriangles i).2.2) / 2

/-- The linear part of the signed ordinary area at the construction. -/
def activeGrad (i : Fin 16) (d : Fin 10 → Point) : ℝ :=
  sareaDeriv (optimalConfiguration (activeTriangles i).1)
      (optimalConfiguration (activeTriangles i).2.1)
      (optimalConfiguration (activeTriangles i).2.2)
      (d (activeTriangles i).1) (d (activeTriangles i).2.1) (d (activeTriangles i).2.2) / 2

/-- The homogeneous quadratic remainder of the signed ordinary area. -/
def activeQuad (i : Fin 16) (d : Fin 10 → Point) : ℝ :=
  activeArea d i

/-- The inward normals in order of the boundary labels `A, B, C, D, E, F, G, H`. -/
def inwardNormal : Fin 8 → Point :=
  ![(1, 0), (0, 1), (0, 1), (-1, 0), (-1, 0), (0, -1), (0, -1), (1, 0)]

/-- The inward component of the displacement at a boundary label. -/
def normalComp (i : Fin 8) (d : Fin 10 → Point) : ℝ :=
  (inwardNormal i).1 * (d (Fin.castLE (by decide) i)).1 +
    (inwardNormal i).2 * (d (Fin.castLE (by decide) i)).2

private theorem sarea_add (p q r dp dq dr : Point) :
    sarea (p + dp) (q + dq) (r + dr) =
      sarea p q r + sareaDeriv p q r dp dq dr + sarea dp dq dr := by
  simp only [sarea, sareaDeriv, Prod.fst_add, Prod.snd_add]
  ring

theorem activeArea_optimal (i : Fin 16) : activeArea optimalConfiguration i = Astar := by
  rw [activeArea, sarea_activeTriangles]
  ring

theorem activeArea_expansion (d : Fin 10 → Point) (i : Fin 16) :
    activeArea (optimalConfiguration + d) i =
      Astar + activeGrad i d + activeQuad i d := by
  rw [← activeArea_optimal i]
  conv_lhs => unfold activeArea
  simp only [Pi.add_apply, sarea_add, activeArea, activeGrad, activeQuad]
  ring

theorem activeGrad_add (i : Fin 16) (d e : Fin 10 → Point) :
    activeGrad i (d + e) = activeGrad i d + activeGrad i e := by
  simp only [activeGrad, sareaDeriv, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  ring

theorem activeGrad_smul (i : Fin 16) (t : ℝ) (d : Fin 10 → Point) :
    activeGrad i (t • d) = t * activeGrad i d := by
  simp only [activeGrad, sareaDeriv, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem activeQuad_smul (i : Fin 16) (t : ℝ) (d : Fin 10 → Point) :
    activeQuad i (t • d) = t ^ 2 * activeQuad i d := by
  simp only [activeQuad, activeArea, sarea, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem normalComp_smul (i : Fin 8) (t : ℝ) (d : Fin 10 → Point) :
    normalComp i (t • d) = t * normalComp i d := by
  simp only [normalComp, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem normalComp_add (i : Fin 8) (d e : Fin 10 → Point) :
    normalComp i (d + e) = normalComp i d + normalComp i e := by
  simp only [normalComp, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  ring

theorem continuous_activeArea (i : Fin 16) : Continuous fun P => activeArea P i := by
  unfold activeArea sarea
  fun_prop

theorem continuous_activeGrad (i : Fin 16) : Continuous (activeGrad i) := by
  unfold activeGrad sareaDeriv
  fun_prop

theorem continuous_activeQuad (i : Fin 16) : Continuous (activeQuad i) :=
  continuous_activeArea i

theorem continuous_normalComp (i : Fin 8) : Continuous (normalComp i) := by
  unfold normalComp
  fun_prop

/-- The two non-unit orbit weights of the active triangles. -/
def L : ℝ := 24 * g ^ 2 - 30 * g + 8

def M : ℝ := 12 * g ^ 2 - 27 * g + 8

def muA : ℝ := 6 * g ^ 2 - 7 * g + 2
def muB : ℝ := 26 * g ^ 2 - 39 * g + 10

/-- Weights on the four active triangle orbits, in the order of the hand proof. -/
def stressWeight : Fin 16 → ℝ :=
  ![L, L, L, L, 1, 1, 1, 1, M, M, M, M, 1, 1, 1, 1]

/-- Weights on the inward normals, constant on the two boundary-label orbits. -/
def normalWeight : Fin 8 → ℝ :=
  ![muA, muA, muB, muB, muA, muA, muB, muB]

theorem all_stress_weights_pos : (∀ i, 0 < stressWeight i) ∧ (∀ i, 0 < normalWeight i) := by
  have hg : g < 8 / 25 := by linarith [g_bounds.2]
  have lower {x y z : ℝ} (hx : 0 ≤ x) (hxy : x * (g + 8 / 25) < y)
      (hval : 0 < x * (8 / 25) ^ 2 - y * (8 / 25) + z) :
      0 < x * g ^ 2 - y * g + z := by
    nlinarith [mul_pos (sub_pos.mpr hg) (sub_pos.mpr hxy)]
  have hL : 0 < L := lower (by norm_num) (by linarith) (by norm_num)
  have hM : 0 < M := lower (by norm_num) (by linarith) (by norm_num)
  have ha : 0 < muA := lower (by norm_num) (by linarith) (by norm_num)
  have hb : 0 < muB := lower (by norm_num) (by linarith) (by norm_num)
  exact ⟨fun i => by fin_cases i <;> simp [stressWeight, hL, hM],
    fun i => by fin_cases i <;> simp [normalWeight, ha, hb]⟩

theorem sum_fin16 (F : Fin 16 → ℝ) :
    ∑ i, F i = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 +
      F 8 + F 9 + F 10 + F 11 + F 12 + F 13 + F 14 + F 15 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring_nf
  rfl

/-- The stressed gradient plus the weighted inward normals vanishes. The
residual coefficient of each coordinate is a multiple of the defining cubic. -/
theorem stress_identity (d : Fin 10 → Point) :
    ∑ i, stressWeight i * activeGrad i d + ∑ i, normalWeight i * normalComp i d = 0 := by
  rw [sum_fin16, Fin.sum_univ_eight]
  simp [stressWeight, normalWeight, activeGrad, sareaDeriv, activeTriangles,
    optimalConfiguration, a, normalComp, inwardNormal, L, M, muA, muB]
  have h := g_root
  unfold f at h
  linear_combination (
    (-(d 0).1 + 3 * (d 0).2 + 3 * (d 1).1 - (d 1).2 +
      (d 4).1 - 3 * (d 4).2 - 3 * (d 5).1 + (d 5).2) / 4 +
    g * ((d 2).1 - (d 3).2 - (d 6).1 + (d 7).2) +
    (3 * g - 7 / 2) * ((d 2).2 - (d 3).1 - (d 6).2 + (d 7).1) +
    (2 * g - 3 / 2) * ((d 8).1 + (d 8).2 - (d 9).1 - (d 9).2)) * h

/-- Every actual feasible perturbation has nonnegative inward normal components. -/
theorem normalComp_nonneg {P : Fin 10 → Point} (hP : ∀ i, P i ∈ unitSquare) (i : Fin 8) :
    0 ≤ normalComp i (P - optimalConfiguration) := by
  fin_cases i <;>
    simp [normalComp, inwardNormal, optimalConfiguration, Pi.sub_apply,
      Prod.fst_sub, Prod.snd_sub] <;>
    first
    | exact (hP _).1
    | exact (hP _).2.2.1
    | exact (hP _).2.1
    | exact (hP _).2.2.2

end Heilbronn.Ten.LocalRigidity
