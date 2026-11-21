module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Setting
import Heilbronn.Ten.SixBoundary.TwoLowerTop.Assembly
import Heilbronn.Ten.SixBoundary.TwoLowerCaps

/-!
# Two lower points, an upper point, and a top-cap point

The eight lower-line orientations are covered by the trees in
`N6_TWO_LOWER_TOP_TABLES.md`. The exterior point may be on a square side.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Normalization
open TwoLowerCaps (Cap)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}

/-- At competitive clearance, the two lower points, upper point and
top-cap point cannot coexist. -/
theorem Placement.excluded (p : Placement a h b c e f X) : False := by
  obtain ⟨a,h,b,c,e,f,X,p,hQ,hP⟩ := p.lower_cases
  rcases hP with hP | hP
  · exact rootsITmixed p hP hQ
  · obtain ⟨a,h,b,c,e,f,X,p,hP,hQ,hn,ha,hb⟩ := p.central_line_cases hP hQ
    exact rootsITcentral p hP hQ ha hb hn

theorem minTriangleArea_lt_threshold (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hP : InCell a h b c e f (X 0) .lower) (hQ : InCell a h b c e f (X 1) .lower)
    (hR : InCell a h b c e f (X 2) .upper) (hS : Cap.top.Outside h c e f (X 3)) :
    minTriangleArea (sixConfig a h b c e f X) < 93/2000 := by
  by_contra! hm
  exact (placement hA hX hm hP hQ hR hS).excluded

private theorem opposite_diagonal_ne {i j : Fin 4}
    (hi : InCell a h b c e f (X i) .lower)
    (hj : 0 < sarea (0,h) (c,0) (X j)) : i ≠ j := by
  rintro rfl
  have hh : 0 < sarea (c,0) (0,h) (X i) := hi.2.2.2
  rw [sarea_swap₁₂] at hh
  linarith only [hh,hj]

/-- The unordered count formulation, including free points on the square sides. -/
theorem not_count (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hL : 2 ≤ cellCount a h b c e f X .lower)
    (hU : 0 < cellCount a h b c e f X .upper)
    (hT : 0 < cellCount a h b c e f X .top) : False := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hL
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hU
  obtain ⟨l,hl⟩ := Finset.card_pos.mp hT
  have hi := mem_cellIndices.mp hi
  have hj := mem_cellIndices.mp hj
  have hk := mem_cellIndices.mp hk
  have hl := Cap.outside_of_inCell (u := .top) (mem_cellIndices.mp hl)
  have hl' := hl.above hA (hX l)
  have hik := opposite_diagonal_ne hi hk.1
  have hjk := opposite_diagonal_ne hj hk.1
  have hil := opposite_diagonal_ne hi hl'
  have hjl := opposite_diagonal_ne hj hl'
  have hkl : k ≠ l := by
    rintro rfl
    exact (not_lt_of_ge hk.2.2.1.le) hl
  let σ : Fin 4 → Fin 4 := ![i,j,k,l]
  have hσ : Function.Injective σ := by
    rw [← List.nodup_ofFn]
    simp [σ,List.ofFn_succ,hij,hik,hil,hjk,hjl,hkl]
  exact (placement (X := X ∘ σ) hA (fun n => hX (σ n))
    (relabel_clearance hm σ hσ) hi hj hk hl).excluded

end Heilbronn.Ten.SixBoundary.TwoLowerTop
