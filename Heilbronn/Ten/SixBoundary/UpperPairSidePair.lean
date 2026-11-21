module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Setting
import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Assembly

/-!
# Two central points and a side pair

The IIRR determinant tree excludes the right-side placement at the
rational clearance. Transposition gives the left-side exclusion.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperPairSidePair

variable {a h b c e f : ℝ} {X : Fin 4 → Point}

theorem minTriangleArea_lt_threshold (hA : NAnchors a h b c e f) (hs : ∀ i, X i ∈ unitSquare)
    (hP : InCell a h b c e f (X 0) .upper) (hQ : InCell a h b c e f (X 1) .upper)
    (hR : sarea (c,0) (1,e) (X 2) < 0) (hS : sarea (c,0) (1,e) (X 3) < 0) :
    minTriangleArea (sixConfig a h b c e f X) < 93/2000 := by
  by_contra! hm
  obtain ⟨Y,p⟩ := exists_placement hA hs hm hP hQ hR hS
  exact p.excluded

private theorem right_side {i : Fin 4} (hi : InCell a h b c e f (X i) .right) :
    sarea (c,0) (1,e) (X i) < 0 := by
  rw [sarea_swap₁₂]
  exact neg_lt_zero.mpr hi.1

private theorem upper_right_ne {i j : Fin 4}
    (hi : InCell a h b c e f (X i) .upper) (hj : InCell a h b c e f (X j) .right) : i ≠ j := by
  rintro rfl
  exact (not_lt_of_gt hi.2.1) (right_side hj)

private theorem not_placement (hA : NAnchors a h b c e f) (hSq : ∀ i, X i ∈ unitSquare)
    (hmin : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j r s : Fin 4}
    (hP : InCell a h b c e f (X i) .upper) (hQ : InCell a h b c e f (X j) .upper)
    (hR : InCell a h b c e f (X r) .right) (hS : InCell a h b c e f (X s) .right)
    (hij : i ≠ j) (hrs : r ≠ s) : False := by
  let σ : Fin 4 → Fin 4 := ![i,j,r,s]
  have hσ : Function.Injective σ := by
    rw [← List.nodup_ofFn]
    simp [σ,List.ofFn_succ,hij,hrs,upper_right_ne hP hR,upper_right_ne hP hS,
      upper_right_ne hQ hR,upper_right_ne hQ hS]
  have hlt := minTriangleArea_lt_threshold (X := X ∘ σ) hA
    (fun k => hSq (σ k)) hP hQ (right_side hR) (right_side hS)
  exact (not_lt_of_ge (relabel_clearance hmin σ hσ)) hlt

/-- A pair in the upper quadrilateral excludes a pair in the right cap. -/
theorem right_not_counts (hA : NAnchors a h b c e f) (hSq : ∀ i, X i ∈ unitSquare)
    (hmin : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hU : 2 ≤ cellCount a h b c e f X .upper) (hR : 2 ≤ cellCount a h b c e f X .right) : False := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hU
  obtain ⟨r,hr,s,hs,hrs⟩ := Finset.one_lt_card.mp hR
  exact not_placement hA hSq hmin (mem_cellIndices.mp hi) (mem_cellIndices.mp hj)
    (mem_cellIndices.mp hr) (mem_cellIndices.mp hs) hij hrs

/-- Transposition excludes the two-left placement at the same clearance. -/
theorem left_not_counts (hA : NAnchors a h b c e f) (hSq : ∀ i, X i ∈ unitSquare)
    (hmin : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hU : 2 ≤ cellCount a h b c e f X .upper) (hL : 2 ≤ cellCount a h b c e f X .left) : False := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hU
  obtain ⟨r,hr,s,hs,hrs⟩ := Finset.one_lt_card.mp hL
  let Y := Nine.SixBoundary.transpose ∘ X
  have hY (k : Fin 4) : Y k ∈ unitSquare :=
    ⟨(hSq k).2.2.1,(hSq k).2.2.2,(hSq k).1,(hSq k).2.1⟩
  have hm : 93/2000 ≤ minTriangleArea (sixConfig b c a h f e Y) := by
    simpa only [Y,minTriangleArea_transpose] using hmin
  exact not_placement (anchors_transpose hA) hY hm
    (inCell_transpose (mem_cellIndices.mp hi)) (inCell_transpose (mem_cellIndices.mp hj))
    (inCell_transpose (mem_cellIndices.mp hr)) (inCell_transpose (mem_cellIndices.mp hs)) hij hrs

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
