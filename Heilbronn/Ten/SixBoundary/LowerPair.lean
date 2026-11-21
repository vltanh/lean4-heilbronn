module

public import Heilbronn.Ten.SixBoundary.Catalogue

/-!
# Two points below the anchor diagonal

The lower virtual triangle contains two actual side contacts as
well as the two diagonal endpoints. Its six-point support bound
imposes the area floor used throughout the two-lower cases.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary

open Normalization
open Nine.SixBoundary (transpose)
open Nine.TypeII (sixPoint_support_case)

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}

/-- The two-lower placement requires a large virtual triangle `OCH`. -/
theorem lower_pair_area (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j : Fin 4} (hij : i ≠ j)
    (hi : InCell a h b c e f (X i) .lower) (hj : InCell a h b c e f (X j) .lower) :
    (64 / 7) * (93 / 1000) ≤ h * c := by
  obtain ⟨ha, hah, _, hb, hbc, _, _, _, _, _⟩ := hA
  have hh := ha.trans hah
  have hc := hb.trans hbc
  have hΔ : 0 < sarea (c, 0) (0, h) (0, 0) := by
    unfold sarea
    nlinarith only [mul_pos hh hc]
  have hCHB : 0 < sarea (c, 0) (0, h) (b, 0) := by
    unfold sarea
    nlinarith only [mul_pos hh (sub_pos.mpr hbc)]
  have hCHA : 0 < sarea (c, 0) (0, h) (0, a) := by
    unfold sarea
    nlinarith only [mul_pos hc (sub_pos.mpr hah)]
  have hCBA : sarea (c, 0) (b, 0) (0, a) < 0 := by
    unfold sarea
    nlinarith only [mul_pos ha (sub_pos.mpr hbc)]
  have hHAB : 0 < sarea (0, h) (0, a) (b, 0) := by
    unfold sarea
    nlinarith only [mul_pos hb (sub_pos.mpr hah)]
  have hCB (p : Point) (hp : InCell a h b c e f p .lower) : sarea (c, 0) (b, 0) p < 0 := by
    rw [sarea_swap₁₂]
    exact neg_neg_of_pos hp.2.2.1
  have hmin' : 93 / 2000 ≤ minTriangleArea ![(c, 0), (0, h), (b, 0), (0, a), X i, X j] :=
    min_selected (m := 4) (n := 2) (by decide) hmin ![3, 1, 2, 0] ![i, j]
      (by decide) (by decide) (by rw [← List.nodup_ofFn]; simp [List.ofFn_succ, hij]) _ (by
        rw [Fin.forall_fin_add]
        constructor
        · intro l
          rw [Fin.append_left]
          fin_cases l <;> rfl
        · intro l
          rw [Fin.append_right, Function.comp_apply, sixConfig_freeIndex]
          fin_cases l <;> rfl)
  have hs := sixPoint_support_case hΔ hCHB (by simp [sarea]) hCHA (by simp [sarea])
    hi.2.2.2 hj.2.2.2 hCBA (hCB _ hi) (hCB _ hj) hHAB hi.1 hj.1
  rw [triangleArea_eq, abs_of_pos hΔ] at hs
  unfold sarea at hs
  nlinarith only [hmin', hs]

/-- Two lower points and two left-cap points would force incompatible triangle areas. -/
theorem not_two_lower_two_left (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l)
    (hi : InCell a h b c e f (X i) .lower) (hj : InCell a h b c e f (X j) .lower)
    (hk : InCell a h b c e f (X k) .left) (hl : InCell a h b c e f (X l) .left) : False := by
  have hs := lower_pair_area hA hmin hij hi hj
  have ht := left_pair_area hA hmin hkl hk hl
  obtain ⟨_, _, hh, _, _, hc, _, _, _, hfc⟩ := hA
  have hp := ht.trans (mul_le_mul_of_nonneg_right hfc (sub_nonneg.mpr hh.le))
  nlinarith only [hs, hp, hc]

/-- The same exclusion holds for the right cap. -/
theorem not_two_lower_two_right (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l)
    (hi : InCell a h b c e f (X i) .lower) (hj : InCell a h b c e f (X j) .lower)
    (hk : InCell a h b c e f (X k) .right) (hl : InCell a h b c e f (X l) .right) : False := by
  have hm : 93 / 2000 ≤ minTriangleArea (sixConfig b c a h f e (transpose ∘ X)) := by
    rw [minTriangleArea_transpose]
    exact hmin
  exact not_two_lower_two_left (anchors_transpose hA) hm hij hkl
    (inCell_transpose hi) (inCell_transpose hj) (inCell_transpose hk) (inCell_transpose hl)

/-- With two lower points, each side cap holds at most one free point. -/
theorem side_capacities_of_two_lower (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hL : 2 ≤ cellCount a h b c e f X .lower) :
    cellCount a h b c e f X .right ≤ 1 ∧ cellCount a h b c e f X .left ≤ 1 := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hL
  constructor
  · by_contra! hs
    obtain ⟨k, hk, l, hl, hkl⟩ := Finset.one_lt_card.mp hs
    exact not_two_lower_two_right hA hmin hij hkl (mem_cellIndices.mp hi)
      (mem_cellIndices.mp hj) (mem_cellIndices.mp hk) (mem_cellIndices.mp hl)
  · by_contra! hs
    obtain ⟨k, hk, l, hl, hkl⟩ := Finset.one_lt_card.mp hs
    exact not_two_lower_two_left hA hmin hij hkl (mem_cellIndices.mp hi)
      (mem_cellIndices.mp hj) (mem_cellIndices.mp hk) (mem_cellIndices.mp hl)

end

end Heilbronn.Ten.SixBoundary
