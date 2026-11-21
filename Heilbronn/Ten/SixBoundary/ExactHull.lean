module

public import Heilbronn.Ten.SixBoundary.ExactHull.Setting
import Heilbronn.Ten.SixBoundary.ExactHull.Assembly

/-!
# The exact six-contact hull

The all-interior placement has two points in HABC and two in HCEF.
These eight lower-line roots exhaust that placement at the clearance
used in `N6_EXACT_HULL.md`.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.ExactHull

open Normalization

variable {a h b c e f : ℝ} {X : Fin 4 → Point}

theorem Placement.excluded (p : Placement a h b c e f X) : False := by
  obtain ⟨a,h,b,c,e,f,X,p,hQ,hP⟩ := p.lower_cases
  rcases hP with hP | hP
  · obtain ⟨Y,q,hY,hZ,ht⟩ := p.orient_upper
    exact rootsIImixed q (hY.symm ▸ hP) (hZ.symm ▸ hQ) ht
  · obtain ⟨a,h,b,c,e,f,X,p,hP,hQ,hn,ha,hb⟩ := p.central_line_cases hP hQ
    obtain ⟨Y,q,hY,hZ,ht⟩ := p.orient_upper
    exact rootsIIcentral q (hY.symm ▸ hP) (hZ.symm ▸ hQ)
      (by change 0 < sarea (0,a) (Y 0) (Y 1); rwa [hY,hZ])
      (by change 0 < sarea (b,0) (Y 0) (Y 1); rwa [hY,hZ])
      (by change sarea (0,h) (Y 0) (Y 1) < 0; rwa [hY,hZ]) ht

theorem minTriangleArea_lt_threshold (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hP : InCell a h b c e f (X 0) .lower) (hQ : InCell a h b c e f (X 1) .lower)
    (hR : InCell a h b c e f (X 2) .upper) (hS : InCell a h b c e f (X 3) .upper) :
    minTriangleArea (sixConfig a h b c e f X) < 93/2000 := by
  by_contra! hm
  exact (placement hA hX hm hP hQ hR hS).excluded

private theorem lower_upper_ne {i j : Fin 4}
    (hi : InCell a h b c e f (X i) .lower)
    (hj : InCell a h b c e f (X j) .upper) : i ≠ j := by
  rintro rfl
  have hh : 0 < sarea (c,0) (0,h) (X i) := hi.2.2.2
  have ht : 0 < sarea (0,h) (c,0) (X i) := hj.1
  rw [sarea_swap₁₂] at hh
  linarith only [hh,ht]

/-- The count formulation for the original, unordered free points. -/
theorem not_counts (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hL : 2 ≤ cellCount a h b c e f X .lower)
    (hU : 2 ≤ cellCount a h b c e f X .upper) : False := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hL
  obtain ⟨k,hk,l,hl,hkl⟩ := Finset.one_lt_card.mp hU
  have hi := mem_cellIndices.mp hi
  have hj := mem_cellIndices.mp hj
  have hk := mem_cellIndices.mp hk
  have hl := mem_cellIndices.mp hl
  have hik := lower_upper_ne hi hk
  have hil := lower_upper_ne hi hl
  have hjk := lower_upper_ne hj hk
  have hjl := lower_upper_ne hj hl
  let σ : Fin 4 → Fin 4 := ![i,j,k,l]
  have hσ : Function.Injective σ := by
    rw [← List.nodup_ofFn]
    simp [σ,List.ofFn_succ,hij,hik,hil,hjk,hjl,hkl]
  exact (placement (X := X ∘ σ) hA (fun n => hX (σ n))
    (relabel_clearance hm σ hσ) hi hj hk hl).excluded

end Heilbronn.Ten.SixBoundary.ExactHull
