module

public import Heilbronn.Ten.SixBoundary.SidePairCases.Setting
public import Heilbronn.Ten.SixBoundary.Relabel
import Heilbronn.Ten.SixBoundary.SidePairCases.GeometryRows

/-!
# Side-pair exclusions for six contacts

A side pair excludes the opposite cap. With a lower point present, it
also excludes the top cap. Both results retain the closed square sides
allowed by the signed cap tests.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.SidePairCases

open Normalization

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point} {m : Mode}

theorem Setting.excluded (p : Setting a h b c e f X m) : False := by
  cases m
  · exact geometryOpposite p
  · rcases le_total (a*c) (b*h) with hc | hc
    · exact geometryBH p hc
    · exact geometryAC p hc

private theorem Setting.exists_of_candidates (hA : NAnchors a h b c e f)
    (hX : ∀ i, X i ∈ unitSquare) (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hQ : sarea (c,0) (1,e) (X 1) < 0) (hR : sarea (c,0) (1,e) (X 2) < 0)
    (hS : match m with
      | .opposite => sarea (f,1) (0,h) (X 3) < 0
      | .top => sarea (1,e) (f,1) (X 3) < 0)
    (hP : m = .top → InCell a h b c e f (X 0) .lower) :
    ∃ Y : Fin 4 → Point, Setting a h b c e f Y m := by
  obtain ⟨i,j,hi,hNested,_,hArea,hSupp,_⟩ := right_pair_closed hA hm
    (by decide : (1 : Fin 4) ≠ 2) (hX 1) (hX 2) hQ hR
  have hsqrt : (69/40 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hcost : (149/20)*(93/1000) ≤ e*(1-b) := by linarith only [hSupp,hsqrt]
  rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨X,hA,hX,hm,hNested,hArea,hcost,hS,hP⟩
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    let Y := X ∘ σ
    exact ⟨Y,hA,fun k => hX (σ k),relabel_clearance hm σ σ.injective,
      hNested,hArea,hcost,hS,hP⟩

private theorem excluded_of_labels (hA : NAnchors a h b c e f)
    (hX : ∀ i, X i ∈ unitSquare) (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (i j k l : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l)
    (hQ : sarea (c,0) (1,e) (X j) < 0) (hR : sarea (c,0) (1,e) (X k) < 0)
    (hS : match m with
      | .opposite => sarea (f,1) (0,h) (X l) < 0
      | .top => sarea (1,e) (f,1) (X l) < 0)
    (hP : m = .top → InCell a h b c e f (X i) .lower) : False := by
  let σ : Fin 4 → Fin 4 := ![i,j,k,l]
  have hs : Function.Injective σ := by
    rw [← List.nodup_ofFn]
    simp [σ,List.ofFn_succ,hij,hik,hil,hjk,hjl,hkl]
  obtain ⟨Y,p⟩ := Setting.exists_of_candidates (X := X ∘ σ) (m := m) hA
    (fun i => hX (σ i)) (relabel_clearance hm σ hs) hQ hR hS hP
  exact p.excluded

set_option maxHeartbeats 0 in
private theorem remaining_label : ∀ i j k : Fin 4, ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  decide +kernel

/-- Two points in the right cap exclude a point in the left cap. -/
theorem right_opposite_false (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k : Fin 4} (hij : i ≠ j) (hi : sarea (c,0) (1,e) (X i) < 0)
    (hj : sarea (c,0) (1,e) (X j) < 0) (hk : sarea (f,1) (0,h) (X k) < 0) : False := by
  have distinct (i : Fin 4) (ht : sarea (c,0) (1,e) (X i) < 0) : i ≠ k := by
    rintro rfl
    exact (not_lt_of_ge (right_signs hA (hX i) ht).2.2.2.1.le) hk
  obtain ⟨r,hri,hrj,hrk⟩ := remaining_label i j k
  exact excluded_of_labels (m := .opposite) hA hX hm r i j k hri hrj hrk hij
    (distinct i hi) (distinct j hj) hi hj hk (by intro h; cases h)

private theorem same_cap_ne_lower {j i : Fin 4}
    (hi : InCell a h b c e f (X i) .lower) (hj : 0 < sarea (0,h) (c,0) (X j)) : i ≠ j := by
  rintro rfl
  have ht : 0 < sarea (c,0) (0,h) (X i) := hi.2.2.2
  rw [sarea_swap₁₂] at ht
  linarith only [ht,hj]

/-- A lower point and a pair in the right cap exclude a point in the top cap. -/
theorem right_lower_top_false (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k l : Fin 4} (hjk : j ≠ k) (hi : InCell a h b c e f (X i) .lower)
    (hj : sarea (c,0) (1,e) (X j) < 0) (hk : sarea (c,0) (1,e) (X k) < 0)
    (hl : sarea (1,e) (f,1) (X l) < 0) : False := by
  obtain ⟨_,_,hjEF,_,_,_,hjHC⟩ := right_signs hA (hX j) hj
  obtain ⟨_,_,hkEF,_,_,_,hkHC⟩ := right_signs hA (hX k) hk
  obtain ⟨_,_,_,_,_,_,hlHC⟩ := top_signs hA (hX l) hl
  have hJL : j ≠ l := by rintro rfl; exact (not_lt_of_ge hjEF.le) hl
  have hKL : k ≠ l := by rintro rfl; exact (not_lt_of_ge hkEF.le) hl
  exact excluded_of_labels (m := .top) hA hX hm i j k l
    (same_cap_ne_lower hi hjHC) (same_cap_ne_lower hi hkHC)
    (same_cap_ne_lower hi hlHC) hjk hJL hKL hj hk hl (fun _ => hi)

/-- The left-cap version of the opposite-cap exclusion. -/
theorem left_opposite_false (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k : Fin 4} (hij : i ≠ j) (hi : sarea (f,1) (0,h) (X i) < 0)
    (hj : sarea (f,1) (0,h) (X j) < 0) (hk : sarea (c,0) (1,e) (X k) < 0) : False := by
  let Y := Nine.SixBoundary.transpose ∘ X
  have hm' : 93/2000 ≤ minTriangleArea (sixConfig b c a h f e Y) := by
    change 93/2000 ≤ minTriangleArea (sixConfig b c a h f e (Nine.SixBoundary.transpose ∘ X))
    rwa [minTriangleArea_transpose]
  have sq (l : Fin 4) : Y l ∈ unitSquare :=
    ⟨(hX l).2.2.1,(hX l).2.2.2,(hX l).1,(hX l).2.1⟩
  apply right_opposite_false (anchors_transpose hA) sq hm' hij
  · simp only [Y,Function.comp_apply,Nine.SixBoundary.transpose,sarea] at hi ⊢
    nlinarith only [hi]
  · simp only [Y,Function.comp_apply,Nine.SixBoundary.transpose,sarea] at hj ⊢
    nlinarith only [hj]
  · simp only [Y,Function.comp_apply,Nine.SixBoundary.transpose,sarea] at hk ⊢
    nlinarith only [hk]

/-- The left-cap version of the exclusion with a lower and a top point. -/
theorem left_lower_top_false (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k l : Fin 4} (hjk : j ≠ k) (hi : InCell a h b c e f (X i) .lower)
    (hj : sarea (f,1) (0,h) (X j) < 0) (hk : sarea (f,1) (0,h) (X k) < 0)
    (hl : sarea (1,e) (f,1) (X l) < 0) : False := by
  let Y := Nine.SixBoundary.transpose ∘ X
  have hm' : 93/2000 ≤ minTriangleArea (sixConfig b c a h f e Y) := by
    change 93/2000 ≤ minTriangleArea (sixConfig b c a h f e (Nine.SixBoundary.transpose ∘ X))
    rwa [minTriangleArea_transpose]
  have sq (l : Fin 4) : Y l ∈ unitSquare :=
    ⟨(hX l).2.2.1,(hX l).2.2.2,(hX l).1,(hX l).2.1⟩
  apply right_lower_top_false (anchors_transpose hA) sq hm' hjk (inCell_transpose hi)
  · simp only [Y,Function.comp_apply,Nine.SixBoundary.transpose,sarea] at hj ⊢
    nlinarith only [hj]
  · simp only [Y,Function.comp_apply,Nine.SixBoundary.transpose,sarea] at hk ⊢
    nlinarith only [hk]
  · simp only [Y,Function.comp_apply,Nine.SixBoundary.transpose,sarea] at hl ⊢
    nlinarith only [hl]

private theorem right_cap_sign {i : Fin 4} (hi : InCell a h b c e f (X i) .right) :
    sarea (c,0) (1,e) (X i) < 0 := by
  rw [sarea_swap₁₂]
  exact neg_lt_zero.mpr hi.1

private theorem left_cap_sign {i : Fin 4} (hi : InCell a h b c e f (X i) .left) :
    sarea (f,1) (0,h) (X i) < 0 := by
  rw [sarea_swap₁₂]
  exact neg_lt_zero.mpr hi.1

private theorem top_cap_sign {i : Fin 4} (hi : InCell a h b c e f (X i) .top) :
    sarea (1,e) (f,1) (X i) < 0 := by
  rw [sarea_swap₁₂]
  exact neg_lt_zero.mpr hi.1

theorem right_pair_opposite_counts (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hR : 2 ≤ cellCount a h b c e f X .right)
    (hL : 0 < cellCount a h b c e f X .left) : False := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hR
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hL
  exact right_opposite_false hA hX hm hij (right_cap_sign (mem_cellIndices.mp hi))
    (right_cap_sign (mem_cellIndices.mp hj)) (left_cap_sign (mem_cellIndices.mp hk))

theorem left_pair_opposite_counts (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hL : 2 ≤ cellCount a h b c e f X .left)
    (hR : 0 < cellCount a h b c e f X .right) : False := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hL
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hR
  exact left_opposite_false hA hX hm hij (left_cap_sign (mem_cellIndices.mp hi))
    (left_cap_sign (mem_cellIndices.mp hj)) (right_cap_sign (mem_cellIndices.mp hk))

theorem right_pair_lower_top_counts (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hB : 0 < cellCount a h b c e f X .lower) (hR : 2 ≤ cellCount a h b c e f X .right)
    (hT : 0 < cellCount a h b c e f X .top) : False := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hB
  obtain ⟨j,hj,k,hk,hjk⟩ := Finset.one_lt_card.mp hR
  obtain ⟨l,hl⟩ := Finset.card_pos.mp hT
  exact right_lower_top_false hA hX hm hjk (mem_cellIndices.mp hi)
    (right_cap_sign (mem_cellIndices.mp hj)) (right_cap_sign (mem_cellIndices.mp hk))
    (top_cap_sign (mem_cellIndices.mp hl))

theorem left_pair_lower_top_counts (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hB : 0 < cellCount a h b c e f X .lower) (hL : 2 ≤ cellCount a h b c e f X .left)
    (hT : 0 < cellCount a h b c e f X .top) : False := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hB
  obtain ⟨j,hj,k,hk,hjk⟩ := Finset.one_lt_card.mp hL
  obtain ⟨l,hl⟩ := Finset.card_pos.mp hT
  exact left_lower_top_false hA hX hm hjk (mem_cellIndices.mp hi)
    (left_cap_sign (mem_cellIndices.mp hj)) (left_cap_sign (mem_cellIndices.mp hk))
    (top_cap_sign (mem_cellIndices.mp hl))


end

end Heilbronn.Ten.SixBoundary.SidePairCases
