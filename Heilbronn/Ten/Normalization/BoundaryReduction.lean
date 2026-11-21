module

public import Heilbronn.Ten.Setup.Families

/-!
# Adjacent occupied corners

The shared affine support and shear lemmas are in `Heilbronn.Common.Normalization`.
This module selects the ordered anchors of Type II or Type III after the adjacent-corner
shear in §4 of `n10/hand/NORMALIZATION.md`.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.BoundaryReduction

open Normalization

/-- Distinct indices can be moved to the first places by a relabelling. -/
private theorem exists_perm_of_injective {k : ℕ} (hk : k ≤ 10) (f : Fin k → Fin 10)
    (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin 10), ∀ m : Fin k, σ (Fin.castLE hk m) = f m :=
  Equiv.Perm.exists_extending_pair _ _ (Fin.castLE_injective hk) hf

private theorem exists_perm₃ {a b c : Fin 10} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ σ : Equiv.Perm (Fin 10), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_injective (k := 3) (by norm_num) ![a, b, c] (by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
  exact ⟨σ, hσ 0, hσ 1, hσ 2⟩

private theorem exists_perm₄ {a b c d : Fin 10} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm (Fin 10), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = d := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_injective (k := 4) (by norm_num) ![a, b, c, d] (by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
  exact ⟨σ, hσ 0, hσ 1, hσ 2, hσ 3⟩

theorem exists_perm₅ {a b c d e : Fin 10} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ∃ σ : Equiv.Perm (Fin 10), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = d ∧ σ 4 = e := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_injective (k := 5) (by norm_num) ![a, b, c, d, e] (by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
  exact ⟨σ, hσ 0, hσ 1, hσ 2, hσ 3, hσ 4⟩

theorem exists_perm₆ {a b c d e f : Fin 10} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (haf : a ≠ f) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    ∃ σ : Equiv.Perm (Fin 10), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = d ∧ σ 4 = e ∧ σ 5 = f := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_injective (k := 6) (by norm_num) ![a, b, c, d, e, f] (by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
  exact ⟨σ, hσ 0, hσ 1, hσ 2, hσ 3, hσ 4, hσ 5⟩

/-- Relabel three canonical corners into the first three slots. -/
theorem exists_typeIII_of_occupied {P : Fin 10 → Point} (hP : ∀ i, P i ∈ unitSquare)
    (hA : Occupied P (0, 0)) (hD : Occupied P (0, 1)) (hC : Occupied P (1, 1)) :
    ∃ Q, Normalizes P Q ∧ IsTypeIII Q := by
  obtain ⟨iA, hiA⟩ := hA
  obtain ⟨iD, hiD⟩ := hD
  obtain ⟨iC, hiC⟩ := hC
  obtain ⟨σ, h0, h1, h2⟩ := exists_perm₃ (a := iA) (b := iD) (c := iC)
    (ne_of_apply_ne P (by rw [hiA, hiD]; norm_num))
    (ne_of_apply_ne P (by rw [hiA, hiC]; norm_num))
    (ne_of_apply_ne P (by rw [hiD, hiC]; norm_num))
  refine ⟨P ∘ σ, .single (.relabel P σ), P (σ 3), P (σ 4), P (σ 5), P (σ 6), P (σ 7),
    P (σ 8), P (σ 9), hP _, hP _, hP _, hP _, hP _, hP _, hP _, ?_⟩
  funext i
  fin_cases i <;> simp [typeIIIConfig, h0, h1, h2, hiA, hiD, hiC]

/-- If the third corner is bottom-right, reflect before relabelling to Type III. -/
theorem exists_typeIII_of_right_corner {P : Fin 10 → Point} (hP : ∀ i, P i ∈ unitSquare)
    (hB : Occupied P (1, 0)) (hD : Occupied P (0, 1)) (hC : Occupied P (1, 1)) :
    ∃ Q, Normalizes P Q ∧ IsTypeIII Q := by
  let g : SquareSymmetry := ⟨false, true, false⟩
  obtain ⟨Q, hPQ, hIII⟩ := exists_typeIII_of_occupied (fun i => g.apply_mem (hP i))
    (occupied_symm g (by norm_num [g, SquareSymmetry.apply]) hB)
    (occupied_symm g (by norm_num [g, SquareSymmetry.apply]) hC)
    (occupied_symm g (by norm_num [g, SquareSymmetry.apply]) hD)
  exact ⟨Q, hPQ.head (.symmetry P g), hIII⟩

/-- If exactly the top corners are occupied and another left contact exists, the
left and bottom contacts are distinct and give the Type-II anchors. -/
theorem exists_typeII_of_left {P : Fin 10 → Point} (hP : ∀ i, P i ∈ unitSquare)
    (j : Fin 10) (hj0 : (P j).2 = 0) (hD : Occupied P (0, 1)) (hC : Occupied P (1, 1))
    (hL : ∃ k, (P k).1 = 0 ∧ (P k).2 < 1)
    (h00 : ¬ Occupied P (0, 0)) (h10 : ¬ Occupied P (1, 0)) :
    ∃ Q, Normalizes P Q ∧ IsTypeII Q ∧ Q 3 = P j := by
  obtain ⟨iD, hiD⟩ := hD
  obtain ⟨iC, hiC⟩ := hC
  obtain ⟨k, hk1, hk2⟩ := hL
  have hlam : 0 < (P k).2 := lt_of_le_of_ne (hP k).2.2.1 fun h =>
    h00 ⟨k, Prod.ext hk1 h.symm⟩
  have hj1 : 0 < (P j).1 := lt_of_le_of_ne (hP j).1 fun h =>
    h00 ⟨j, Prod.ext h.symm hj0⟩
  have hj2 : (P j).1 < 1 := lt_of_le_of_ne (hP j).2.1 fun h =>
    h10 ⟨j, Prod.ext h hj0⟩
  have hDC : iD ≠ iC := ne_of_apply_ne P (by rw [hiD, hiC]; norm_num)
  have hDk : iD ≠ k := ne_of_apply_ne P fun h => by
    rw [hiD] at h; rw [← h] at hk2; norm_num at hk2
  have hDj : iD ≠ j := ne_of_apply_ne P fun h => by
    rw [hiD] at h; rw [← h] at hj0; norm_num at hj0
  have hCk : iC ≠ k := ne_of_apply_ne P fun h => by
    rw [hiC] at h; rw [← h] at hk1; norm_num at hk1
  have hCj : iC ≠ j := ne_of_apply_ne P fun h => by
    rw [hiC] at h; rw [← h] at hj0; norm_num at hj0
  have hkj : k ≠ j := ne_of_apply_ne P fun h => by rw [h] at hk1; linarith
  obtain ⟨σ, h0, h1, h2, h3⟩ := exists_perm₄ hDC hDk hDj hCk hCj hkj
  refine ⟨P ∘ σ, .single (.relabel P σ), ?_, by simp [h3]⟩
  refine ⟨(P k).2, (P j).1, P (σ 4), P (σ 5),
    P (σ 6), P (σ 7), P (σ 8), P (σ 9), hj1, hj2, hlam, hk2,
    hP _, hP _, hP _, hP _, hP _, hP _,
    fun h => h00 ((occupied_comp_perm_iff σ _).1 h),
    fun h => h10 ((occupied_comp_perm_iff σ _).1 h), ?_⟩
  funext i
  fin_cases i <;> simp [typeIIConfig, h0, h1, h2, h3, hiD, hiC] <;> ext <;> simp [hk1, hj0]

/-- The adjacent-corner normalization. Three occupied corners give Type III after a
symmetry and a relabelling. Otherwise, keep the top corners and create a left contact
if necessary. If it is also a bottom contact, the result is Type III. The remaining
possibility has exactly the two top corners and the Type-II anchors. -/
theorem exists_typeII_or_typeIII_of_noExpand {P : Fin 10 → Point} (hP : NoExpand P)
    (hpos : 0 < minTriangleArea P) (hD : Occupied P (0, 1)) (hC : Occupied P (1, 1)) :
    ∃ Q : Fin 10 → Point, Normalizes P Q ∧ (IsTypeII Q ∨ IsTypeIII Q) := by
  have classify (R : Fin 10 → Point) (hR : NoExpand R) (hrpos : 0 < minTriangleArea R)
      (hRtL : Occupied R (0, 1)) (hRtR : Occupied R (1, 1))
      (h00 : ¬ Occupied R (0, 0)) (h10 : ¬ Occupied R (1, 0))
      (hRL : ∃ k, (R k).1 = 0 ∧ (R k).2 < 1) :
      ∃ Q, Normalizes R Q ∧ (IsTypeII Q ∨ IsTypeIII Q) := by
    obtain ⟨-, ⟨j, hj⟩, -, -⟩ := side_contacts_of_noExpand hR hrpos
    obtain ⟨Q, hRQ, hII, -⟩ := exists_typeII_of_left hR.1 j hj hRtL hRtR hRL h00 h10
    exact ⟨Q, hRQ, Or.inl hII⟩
  by_cases h00 : Occupied P (0, 0)
  · obtain ⟨Q, hPQ, hIII⟩ := exists_typeIII_of_occupied hP.1 h00 hD hC
    exact ⟨Q, hPQ, Or.inr hIII⟩
  by_cases h10 : Occupied P (1, 0)
  · obtain ⟨Q, hPQ, hIII⟩ := exists_typeIII_of_right_corner hP.1 h10 hD hC
    exact ⟨Q, hPQ, Or.inr hIII⟩
  by_cases hL : ∃ k, (P k).1 = 0 ∧ (P k).2 < 1
  · exact classify P hP hpos hD hC h00 h10 hL
  obtain ⟨s, hfeas, hD', hC', hL'⟩ := exists_adjacent_shear_of_noExpand hP hpos hD hC hL
  let R := shearX s 1 ∘ P
  have hStep : NormStep P R := .xShear s 1 hP.1 hfeas
  have hR : NoExpand R := hP.shearX hfeas
  have hRpos : 0 < minTriangleArea R := by
    change 0 < minTriangleArea (shearX s 1 ∘ P)
    rwa [minTriangleArea_shearX]
  by_cases hR00 : Occupied R (0, 0)
  · obtain ⟨Q, hRQ, hIII⟩ := exists_typeIII_of_occupied hR.1 hR00 hD' hC'
    exact ⟨Q, hRQ.head hStep, Or.inr hIII⟩
  by_cases hR10 : Occupied R (1, 0)
  · obtain ⟨Q, hRQ, hIII⟩ := exists_typeIII_of_right_corner hR.1 hR10 hD' hC'
    exact ⟨Q, hRQ.head hStep, Or.inr hIII⟩
  obtain ⟨Q, hRQ, hfam⟩ := classify R hR hRpos hD' hC' hR00 hR10 hL'
  exact ⟨Q, hRQ.head hStep, hfam⟩

end Heilbronn.Ten.BoundaryReduction
