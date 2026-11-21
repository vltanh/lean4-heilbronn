module

public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.Setting
import Heilbronn.Ten.SixBoundary.TwoLowerCaps.Assembly
import Heilbronn.Ten.SixBoundary.TwoLowerCaps.TopAssembly

/-!
# Two lower points with two exterior cap occupants

The right/top, left/top, right/left and top/top models of `N6_TWO_LOWER_CAPS.md`
retain their location assignments under lower relabeling and physical
transposition. They all allow points on the closed square sides.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Normalization

variable {a h b c e f : ℝ} {X : Fin 4 → Point} {m : Model}

theorem Placement.excluded (p : Placement a h b c e f X m) : False := by
  obtain ⟨a,h,b,c,e,f,X,m,p,hQ,hP⟩ := p.lower_cases
  rcases hP with hP | hP
  · cases m
    · exact rootsRTmixed p hP hQ
    · exact rootsLTmixed p hP hQ
    · exact rootsRLmixed p hP hQ
    · obtain ⟨Y,q,hY,hZ,ht⟩ := p.orient_top
      exact rootsTTmixed q (hY.symm ▸ hP) (hZ.symm ▸ hQ) ht
  · obtain ⟨a,h,b,c,e,f,X,m,p,hP,hQ,hn,ha,hb⟩ := p.central_line_cases hP hQ
    cases m
    · exact rootsRTcentral p hP hQ ha hb hn
    · exact rootsLTcentral p hP hQ ha hb hn
    · exact rootsRLcentral p hP hQ ha hb hn
    · obtain ⟨Y,q,hY,hZ,ht⟩ := p.orient_top
      exact rootsTTcentral q (hY.symm ▸ hP) (hZ.symm ▸ hQ)
        (by change 0 < sarea (0,a) (Y 0) (Y 1); rwa [hY,hZ])
        (by change 0 < sarea (b,0) (Y 0) (Y 1); rwa [hY,hZ])
        (by change sarea (0,h) (Y 0) (Y 1) < 0; rwa [hY,hZ]) ht

theorem minTriangleArea_lt_threshold (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hP : InCell a h b c e f (X 0) .lower) (hQ : InCell a h b c e f (X 1) .lower)
    (hR : m.first.Outside h c e f (X 2)) (hS : m.second.Outside h c e f (X 3)) :
    minTriangleArea (sixConfig a h b c e f X) < 93/2000 := by
  by_contra! hm
  exact (placement hA hX hm hP hQ hR hS).excluded

def Cap.cell : Cap → Cell
  | .right => .right
  | .top => .top
  | .left => .left

theorem Cap.outside_of_inCell {Y : Point} {u : Cap}
    (hY : InCell a h b c e f Y u.cell) : u.Outside h c e f Y := by
  cases u
  · change sarea (c,0) (1,e) Y < 0
    rw [sarea_swap₁₂]
    exact neg_lt_zero.mpr hY.1
  · change sarea (1,e) (f,1) Y < 0
    rw [sarea_swap₁₂]
    exact neg_lt_zero.mpr hY.1
  · change sarea (f,1) (0,h) Y < 0
    rw [sarea_swap₁₂]
    exact neg_lt_zero.mpr hY.1

private theorem lower_cap_ne (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    {i j : Fin 4} {u : Cap} (hi : InCell a h b c e f (X i) .lower)
    (hj : u.Outside h c e f (X j)) : i ≠ j := by
  rintro rfl
  have hh := hj.above hA (hX i)
  have ht : 0 < sarea (c,0) (0,h) (X i) := hi.2.2.2
  rw [sarea_swap₁₂] at ht
  linarith only [hh,ht]

private theorem cap_pair_ne (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    {i j : Fin 4} (hi : m.first.Outside h c e f (X i))
    (hj : m.second.Outside h c e f (X j)) (hne : m ≠ .topTop) : i ≠ j := by
  rintro rfl
  cases m
  · exact (not_lt_of_ge (SidePairCases.right_signs hA (hX i) hi).2.2.1.le) hj
  · exact (not_lt_of_ge (SidePairCases.left_signs hA (hX i) hi).2.2.2.1.le) hj
  · exact (not_lt_of_ge (SidePairCases.right_signs hA (hX i) hi).2.2.2.1.le) hj
  · exact hne rfl

private theorem excluded_of_labels {m : Model}
    (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l)
    (hi : InCell a h b c e f (X i) .lower) (hj : InCell a h b c e f (X j) .lower)
    (hk : m.first.Outside h c e f (X k)) (hl : m.second.Outside h c e f (X l)) : False := by
  have hik := lower_cap_ne hA hX hi hk
  have hil := lower_cap_ne hA hX hi hl
  have hjk := lower_cap_ne hA hX hj hk
  have hjl := lower_cap_ne hA hX hj hl
  let σ : Fin 4 → Fin 4 := ![i,j,k,l]
  have hσ : Function.Injective σ := by
    rw [← List.nodup_ofFn]
    simp [σ,List.ofFn_succ,hij,hik,hil,hjk,hjl,hkl]
  exact (placement (X := X ∘ σ) (m := m) hA (fun n => hX (σ n))
    (relabel_clearance hm σ hσ) hi hj hk hl).excluded

/-- Any two lower labels and one label in each of two distinct exterior caps
give the same contradiction, regardless of their order. -/
theorem not_counts {m : Model} (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hL : 2 ≤ cellCount a h b c e f X .lower)
    (hR : 0 < cellCount a h b c e f X m.first.cell)
    (hS : 0 < cellCount a h b c e f X m.second.cell) (hne : m ≠ .topTop := by decide) : False := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hL
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hR
  obtain ⟨l,hl⟩ := Finset.card_pos.mp hS
  have hk := Cap.outside_of_inCell (u := m.first) (mem_cellIndices.mp hk)
  have hl := Cap.outside_of_inCell (u := m.second) (mem_cellIndices.mp hl)
  exact excluded_of_labels (m := m) hA hX hm hij (cap_pair_ne (m := m) hA hX hk hl hne)
    (mem_cellIndices.mp hi) (mem_cellIndices.mp hj) hk hl

/-- The same-top-cap placement excludes two lower points as well. -/
theorem not_top_counts (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hL : 2 ≤ cellCount a h b c e f X .lower)
    (hT : 2 ≤ cellCount a h b c e f X .top) : False := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hL
  obtain ⟨k,hk,l,hl,hkl⟩ := Finset.one_lt_card.mp hT
  exact excluded_of_labels (m := .topTop) hA hX hm hij hkl
    (mem_cellIndices.mp hi) (mem_cellIndices.mp hj)
    (Cap.outside_of_inCell (u := .top) (mem_cellIndices.mp hk))
    (Cap.outside_of_inCell (u := .top) (mem_cellIndices.mp hl))

theorem not_right_pair (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l)
    (hi : InCell a h b c e f (X i) .lower) (hj : InCell a h b c e f (X j) .lower)
    (hk : Cap.right.Outside h c e f (X k)) (hl : Cap.right.Outside h c e f (X l)) : False := by
  have hs := lower_pair_area hA hm hij hi hj
  obtain ⟨p,_,_,_,_,hp,_,_⟩ := right_pair_closed hA hm hkl (hX k) (hX l) hk hl
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,_,_⟩ := hA
  unfold sarea at hp
  have hu : 3*(93/1000 : ℝ) ≤ e*(1-c) := by
    nlinarith only [hp,mul_nonneg (sub_nonneg.mpr hc.le) (hX p).2.2.1,
      mul_nonneg (ha.trans_le hae).le (sub_nonneg.mpr (hX p).2.1)]
  nlinarith only [hu,hs,hh,mul_nonneg (sub_nonneg.mpr heh) (sub_pos.mpr hc).le]

theorem not_left_pair (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l)
    (hi : InCell a h b c e f (X i) .lower) (hj : InCell a h b c e f (X j) .lower)
    (hk : Cap.left.Outside h c e f (X k)) (hl : Cap.left.Outside h c e f (X l)) : False := by
  let T := Nine.SixBoundary.transpose ∘ X
  have hT (i : Fin 4) : T i ∈ unitSquare :=
    ⟨(hX i).2.2.1,(hX i).2.2.2,(hX i).1,(hX i).2.1⟩
  have hm' : 93/2000 ≤ minTriangleArea (sixConfig b c a h f e T) := by
    simpa only [T,minTriangleArea_transpose] using hm
  exact not_right_pair (anchors_transpose hA) hT hm' hij hkl
    (inCell_transpose hi) (inCell_transpose hj) hk.transpose hl.transpose

/-- All six unordered pairs of exterior cap locations are excluded, including
the outer square edges of the caps. -/
theorem exterior_pair_lt_threshold (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hP : InCell a h b c e f (X 0) .lower) (hQ : InCell a h b c e f (X 1) .lower)
    {u v : Cap} (hR : u.Outside h c e f (X 2)) (hS : v.Outside h c e f (X 3)) :
    minTriangleArea (sixConfig a h b c e f X) < 93/2000 := by
  by_contra! hm
  have swap (m : Model) (hr : m.first.Outside h c e f (X 3))
      (hs : m.second.Outside h c e f (X 2)) : False :=
    excluded_of_labels (m := m) hA hX hm (by decide : (0 : Fin 4) ≠ 1)
      (by decide : (3 : Fin 4) ≠ 2) hP hQ hr hs
  cases u <;> cases v
  · exact not_right_pair hA hX hm (by decide) (by decide) hP hQ hR hS
  · exact (placement (m := .rightTop) hA hX hm hP hQ hR hS).excluded
  · exact (placement (m := .rightLeft) hA hX hm hP hQ hR hS).excluded
  · exact swap .rightTop hS hR
  · exact (placement (m := .topTop) hA hX hm hP hQ hR hS).excluded
  · exact swap .leftTop hS hR
  · exact swap .rightLeft hS hR
  · exact (placement (m := .leftTop) hA hX hm hP hQ hR hS).excluded
  · exact not_left_pair hA hX hm (by decide) (by decide) hP hQ hR hS

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
