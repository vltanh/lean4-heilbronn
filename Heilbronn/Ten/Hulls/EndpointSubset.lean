module

public import Heilbronn.Common.Plane

/-! Selecting a subconfiguration with two prescribed endpoints. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten

/-- Adjoin two prescribed vertices to a selected subset of points of their closed triangle. -/
theorem exists_endpoint_subset {n : ℕ} {P : Fin n → Point} {A B C : Point}
    {a b : Fin n} (hab : a ≠ b) (ha : P a = A) (hb : P b = B) {s : Finset (Fin n)}
    (hna : a ∉ s) (hnb : b ∉ s) (hs : ∀ i ∈ s, P i ∈ convexHull ℝ ({A, B, C} : Set Point))
    {k : ℕ} (hk : 1 ≤ k) (hcard : k ≤ s.card) :
    ∃ (X : Fin k → Point), (∀ i, X i ∈ convexHull ℝ ({A, B, C} : Set Point)) ∧
      minTriangleArea P ≤ minTriangleArea (Fin.append ![A, B] X) := by
  classical
  have hle : Fintype.card (Fin k) ≤ s.card := by simpa using hcard
  obtain ⟨g, hg⟩ := Function.Embedding.exists_of_card_le_finset hle
  have hgs (i : Fin k) : g i ∈ s := hg (Set.mem_range_self i)
  let f : Fin 2 → Fin n := ![a, b]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm]
  have hsep (i : Fin 2) (j : Fin k) : f i ≠ g j := by
    have e₁ : a ≠ g j := fun h => hna (h ▸ hgs j)
    have e₂ : b ≠ g j := fun h => hnb (h ▸ hgs j)
    fin_cases i <;> assumption
  refine ⟨P ∘ g, fun i => hs (g i) (hgs i), ?_⟩
  apply min_sub (le_refl _) _ (Fin.append f g) (by omega)
    (Fin.append_injective_iff.mpr ⟨hf, g.injective, hsep⟩)
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j <;> simp [f, ha, hb]
  · simp

end Heilbronn.Ten
