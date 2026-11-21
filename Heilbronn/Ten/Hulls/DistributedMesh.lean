module

public import Heilbronn.Nine.Corners.CornerFamilies.SixPoint

/-! The distributed mesh with a fixed counterclockwise outer triangle. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.DistributedMesh

open Heilbronn.Nine.CornerFamilies
  (Distributed MeshLabelled distributed_cyc distributed_swap exists_mesh_labelling meshLabelled_of_distributed)

/-- Relabeling the inner triple preserves the distributed property. -/
theorem perm_distributed {A B C : Point} {X : Fin 3 → Point}
    (h : Distributed A B C (X 0) (X 1) (X 2)) (σ : Equiv.Perm (Fin 3)) :
    Distributed A B C (X (σ 0)) (X (σ 1)) (X (σ 2)) := by
  have catalogue : ∀ τ : Equiv.Perm (Fin 3),
      (τ 0 = 0 ∧ τ 1 = 1 ∧ τ 2 = 2) ∨ (τ 0 = 1 ∧ τ 1 = 2 ∧ τ 2 = 0) ∨
      (τ 0 = 2 ∧ τ 1 = 0 ∧ τ 2 = 1) ∨ (τ 0 = 0 ∧ τ 1 = 2 ∧ τ 2 = 1) ∨
      (τ 0 = 2 ∧ τ 1 = 1 ∧ τ 2 = 0) ∨ (τ 0 = 1 ∧ τ 1 = 0 ∧ τ 2 = 2) := by
    decide +kernel
  rcases catalogue σ with ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ |
      ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ <;> rw [h₀, h₁, h₂]
  exacts [h, distributed_cyc (distributed_cyc h), distributed_cyc h,
    distributed_cyc (distributed_cyc (distributed_swap h)), distributed_cyc (distributed_swap h), distributed_swap h]

/-- Choose a complete mesh labeling of the interior triple without changing the outer labels. -/
theorem exists_labelled {A B C : Point} {X : Fin 3 → Point} (hpos : 0 < sarea A B C)
    (hdist : Distributed A B C (X 0) (X 1) (X 2))
    (hmin : 0 < minTriangleArea ![A, B, C, X 0, X 1, X 2]) :
    ∃ σ : Equiv.Perm (Fin 3), MeshLabelled A B C (X (σ 0)) (X (σ 1)) (X (σ 2)) := by
  obtain ⟨σ, hz, hx⟩ := exists_mesh_labelling _ _ _ _ _ _ hdist hmin
  let e : Fin 6 → Fin 6 := Fin.append (Fin.castLE (by decide) : Fin 3 → Fin 6) (Fin.natAdd 3 ∘ σ)
  have he : Function.Injective e := Fin.append_injective_iff.mpr
    ⟨Fin.castLE_injective _, (Fin.natAdd_injective 3 3).comp σ.injective, fun i j => by
      intro he
      have hv := congrArg Fin.val he
      change i.val = 3 + (σ j).val at hv
      omega⟩
  have hall (i : Fin 3) : ![X 0, X 1, X 2] i = X i := by fin_cases i <;> rfl
  have hGP : 0 < minTriangleArea ![A, B, C, X (σ 0), X (σ 1), X (σ 2)] :=
    hmin.trans_le (min_sub (le_refl _) _ e (by decide) he (fun i => by
      refine Fin.addCases (m := 3) (n := 3) (fun j => ?_) (fun j => ?_) i
      · fin_cases j <;> rfl
      · have eq (k : Fin 3) : (![A, B, C, X 0, X 1, X 2] : Fin 6 → Point) (Fin.natAdd 3 k) = X k := by
          fin_cases k <;> rfl
        simp only [e, Fin.append_right, Function.comp_apply, eq]
        fin_cases j <;> rfl))
  refine ⟨σ, meshLabelled_of_distributed _ _ _ _ _ _ hpos (perm_distributed hdist σ) hGP ?_ ?_⟩
  · simpa only [hall] using hz
  · simpa only [hall] using hx

end Heilbronn.Ten.DistributedMesh
