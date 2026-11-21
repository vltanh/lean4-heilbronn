module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.MixedPhysical

/-!
# Actual point labels and transport of the signed support constraints
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour

open Nine.TypeII (hsA hsE hsH hsF ptB ptC ptD ptE)
open Nine.OppositeCorners

local notation "σ" => ((93 : ℝ) / 1000)

namespace Support

variable {F : Frame} (S : Support F)

theorem unmap_pos {A B C : Point} (h : 0 < sarea (S.map A) (S.map B) (S.map C)) :
    0 < sarea B A C := by
  have h' : 0 < (1 / S.area) * sarea B A C := by
    rw [sarea_swap₁₂, mul_neg, ← neg_mul, ← S.map_area]
    exact h
  exact pos_of_mul_pos_right h' (one_div_nonneg.mpr S.area_pos.le)

theorem unmap_triangle {A B C X : Point} (h : InTriangle (S.map X) (S.map A) (S.map B) (S.map C)) :
    InTriangle X A C B :=
  ⟨S.unmap_pos h.2.2, S.unmap_pos h.2.1, S.unmap_pos h.1⟩

theorem reflection_pos {A B C : Point}
    (h : 0 < sarea (rho (S.map A)) (rho (S.map B)) (rho (S.map C))) : 0 < sarea A B C := by
  rw [sarea_rho, S.map_area, neg_mul, neg_neg] at h
  exact pos_of_mul_pos_right h (one_div_nonneg.mpr S.area_pos.le)

theorem reflection_triangle {A B C X : Point}
    (h : InTriangle (rho (S.map X)) (rho (S.map A)) (rho (S.map B)) (rho (S.map C))) :
    InTriangle X A B C :=
  ⟨S.reflection_pos h.1, S.reflection_pos h.2.1, S.reflection_pos h.2.2⟩

end Support

namespace PhysicalPair

variable {F : Frame} {S : Support F} {N : Normal S} {mirror : Bool} (M : PhysicalPair N mirror)

def vertices : Fin 8 → Point := ![F.D, F.C, F.E, F.B, S.H, S.G, M.P, M.Q]

private theorem free_ne {i : Fin 4} (hi : i = S.r 2 ∨ i = S.r 3) {j : Fin 4}
    (hj : j = 0 ∨ j = 1) : i ≠ S.r j := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> exact S.distinct.ne (by decide)

theorem floor : σ / 2 ≤ minTriangleArea M.vertices := by
  let r : Fin 4 → Fin 4 := ![S.r 0, S.r 1, M.p, M.q]
  have hi : Function.Injective r := by
    rw [← List.nodup_ofFn]
    simp [r, List.ofFn_succ, S.distinct.ne (show (0 : Fin 4) ≠ 1 by decide),
      (free_ne M.p_free (Or.inl rfl)).symm, (free_ne M.q_free (Or.inl rfl)).symm,
      (free_ne M.p_free (Or.inr rfl)).symm, (free_ne M.q_free (Or.inr rfl)).symm, M.distinct]
  let indices : Fin 8 → Fin 10 := Fin.append (m := 4) (n := 4) (Fin.castLE (by decide : 4 ≤ 10)) (Fin.natAdd 6 ∘ r)
  have hindices : Function.Injective indices := by
    apply Fin.append_injective_iff.mpr
    refine ⟨Fin.castLE_injective _, (Fin.natAdd_injective 4 6).comp hi, ?_⟩
    intro i j hn
    have h := congrArg Fin.val hn
    simp at h
    omega
  have hf : σ / 2 ≤ minTriangleArea F.vertices := by
    norm_num
    exact F.ordinary_floor
  apply min_sub hf _ indices (by decide) hindices
  intro i
  fin_cases i <;> first | rfl | exact (F.vertices_right _).symm

theorem signed (i j k : Fin 8) (h : 0 < sarea (M.vertices i) (M.vertices j) (M.vertices k)) :
    σ ≤ sarea (M.vertices i) (M.vertices j) (M.vertices k) := by
  have hij : i ≠ j := by rintro rfl; rw [sarea_self₁₂] at h; exact h.false
  have hjk : j ≠ k := by rintro rfl; rw [sarea_self₂₃] at h; exact h.false
  have hik : i ≠ k := by rintro rfl; rw [sarea_self₁₃] at h; exact h.false
  have hh := sarea_ge_of_le_min_of_pos (by norm_num : 0 < σ / 2) M.floor i j k h hij hjk hik
  linarith only [hh]

theorem negative (i j k : Fin 8) (h : sarea (M.vertices i) (M.vertices j) (M.vertices k) < 0) :
    sarea (M.vertices i) (M.vertices j) (M.vertices k) ≤ -σ := by
  have hg := M.signed j i k (by rw [sarea_swap₁₂]; linarith only [h])
  rw [sarea_swap₁₂] at hg
  linarith only [hg]

theorem nonzero (i j k : Fin 8) (hij : i ≠ j := by decide) (hjk : j ≠ k := by decide)
    (hik : i ≠ k := by decide) : sarea (M.vertices i) (M.vertices j) (M.vertices k) ≠ 0 :=
  sarea_ne_zero_of_min_pos (lt_of_lt_of_le (by norm_num) M.floor) i j k hij hjk hik

theorem fan_floor (i j k u : Fin 8)
    (h : InTriangle (M.vertices u) (M.vertices i) (M.vertices j) (M.vertices k)) :
    3 * σ ≤ sarea (M.vertices i) (M.vertices j) (M.vertices k) := by
  linarith only [M.signed i j u h.1, M.signed j k u h.2.1, M.signed k i u h.2.2,
    sarea_add_sarea_add_sarea (M.vertices i) (M.vertices j) (M.vertices k) (M.vertices u)]

theorem threshold_area (_M : PhysicalPair N mirror) : S.normalized_threshold * S.area = σ := by
  exact div_mul_cancel₀ _ S.area_pos.ne'

end PhysicalPair

end Heilbronn.Ten.AdjacentCorners.OneTwoFour
