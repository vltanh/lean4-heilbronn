module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide
import Heilbronn.Ten.SixBoundary.Relabel

/-! The unordered count formulation of the two-lower side-cap exclusion. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Normalization

/-- The corresponding exterior cell of the six-contact placement partition. -/
def Side.cell : Side → Cell
  | .right => .right
  | .left => .left

/-- The count formulation, for the original unordered free points in the open square. -/
theorem not_count {a h b c e f : ℝ} {X : Fin 4 → Point} {u : Side}
    (hA : NAnchors a h b c e f) (hX : ∀ i, InOpenSquare (X i))
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hL : 2 ≤ cellCount a h b c e f X .lower)
    (hU : 0 < cellCount a h b c e f X .upper)
    (hS : 0 < cellCount a h b c e f X u.cell) : False := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hL
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hU
  obtain ⟨l,hl⟩ := Finset.card_pos.mp hS
  have hi := mem_cellIndices.mp hi
  have hj := mem_cellIndices.mp hj
  have hk := mem_cellIndices.mp hk
  have hl := mem_cellIndices.mp hl
  have distinct {i j : Fin 4} {u v : Cell} (hne : u ≠ v)
      (hi : InCell a h b c e f (X i) u) (hj : InCell a h b c e f (X j) v) : i ≠ j := by
    rintro rfl
    obtain ⟨k,_,hu⟩ := free_placement hA hm i (hX i)
    exact hne ((hu u hi).trans (hu v hj).symm)
  have hik := distinct (by decide : Cell.lower ≠ .upper) hi hk
  have hjk := distinct (by decide : Cell.lower ≠ .upper) hj hk
  have hlower : Cell.lower ≠ u.cell := by cases u <;> decide
  have hupper : Cell.upper ≠ u.cell := by cases u <;> decide
  have hil := distinct hlower hi hl
  have hjl := distinct hlower hj hl
  have hkl := distinct hupper hk hl
  let σ : Fin 4 → Fin 4 := ![i,j,k,l]
  have hσ : Function.Injective σ := by
    rw [← List.nodup_ofFn]
    simp [σ,List.ofFn_succ,hij,hik,hil,hjk,hjl,hkl]
  let W := X ∘ σ
  have sq (n : Fin 4) : W n ∈ unitSquare :=
    ⟨(hX (σ n)).1.le,(hX (σ n)).2.1.le,(hX (σ n)).2.2.1.le,(hX (σ n)).2.2.2.le⟩
  have hm' : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f W) :=
    relabel_clearance hm σ hσ
  have side : u.outside h c e f (W 3) := by
    cases u
    · change sarea (c,0) (1,e) (X l) < 0
      rw [sarea_swap₁₂]
      exact neg_lt_zero.mpr hl.1
    · change sarea (f,1) (0,h) (X l) < 0
      rw [sarea_swap₁₂]
      exact neg_lt_zero.mpr hl.1
  exact excluded (X := W) (u := u) ⟨hA,sq,hm',hi,hj,hk,side⟩


end Heilbronn.Ten.SixBoundary.TwoLowerSide
