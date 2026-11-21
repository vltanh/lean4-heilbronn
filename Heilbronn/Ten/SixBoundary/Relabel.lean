module

public import Heilbronn.Ten.SixBoundary.Capacity

/-! Relabeling the four free points while fixing the six contacts. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary

def relabelIndex (σ : Fin 4 → Fin 4) : Fin 10 → Fin 10 :=
  Fin.append (Fin.castAdd 4) (freeIndex ∘ σ)

private theorem relabelIndex_injective {σ : Fin 4 → Fin 4} (hσ : Function.Injective σ) :
    Function.Injective (relabelIndex σ) :=
  Fin.append_injective_iff.mpr ⟨Fin.castAdd_injective 6 4,freeIndex_injective.comp hσ,
    fun i j => freeIndex_ne_anchor (σ j) i.isLt |>.symm⟩

private theorem as_append (a h b c e f : ℝ) (X : Fin 4 → Point) :
    sixConfig a h b c e f X = Fin.append ![(0,a),(0,h),(b,0),(c,0),(1,e),(f,1)] X := by
  funext i
  fin_cases i <;> rfl

private theorem relabel_values (a h b c e f : ℝ) (X : Fin 4 → Point) (σ : Fin 4 → Fin 4) :
    sixConfig a h b c e f (X ∘ σ) = sixConfig a h b c e f X ∘ relabelIndex σ := by
  rw [as_append, as_append]
  funext i
  refine Fin.addCases (m := 6) (n := 4) (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply,relabelIndex,Fin.append_left]
  · simp only [Function.comp_apply,relabelIndex,Fin.append_right,freeIndex]

/-- An injective free-point relabeling preserves a lower bound on clearance. -/
theorem relabel_clearance {a h b c e f t : ℝ} {X : Fin 4 → Point}
    (hm : t ≤ minTriangleArea (sixConfig a h b c e f X)) (σ : Fin 4 → Fin 4)
    (hσ : Function.Injective σ) : t ≤ minTriangleArea (sixConfig a h b c e f (X ∘ σ)) := by
  rw [relabel_values]
  exact hm.trans (le_min_comp (by decide) _ (relabelIndex_injective hσ))

end Heilbronn.Ten.SixBoundary
