module

public import Heilbronn.Ten.SixBoundary.Catalogue
public import Heilbronn.Ten.Hulls.QuadrilateralThree

/-!
# Capacity of the upper anchor quadrilateral

The doubled area of `HCEF` is `1 - (h - e) * (c - f)`. The universal
seven-point quadrilateral bound therefore leaves room for at most two
free points above the anchor diagonal and inside the anchor hull.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary

open Normalization
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}

/-- The upper anchor quadrilateral is strictly convex in cyclic order. -/
theorem upper_convex (hA : NAnchors a h b c e f) :
    ConvexQuad (0, h) (c, 0) (1, e) (f, 1) := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, hae, heh, hbf, hfc⟩ := hA
  have hh0 := ha.trans hah
  have hc0 := hb.trans hbc
  have he := ha.trans_le hae
  have hf := hb.trans_le hbf
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sarea
    nlinarith only [mul_pos hc0 he, mul_pos hh0 (sub_pos.mpr hc)]
  · unfold sarea
    nlinarith only [hc, mul_nonneg he.le (sub_nonneg.mpr hfc)]
  · unfold sarea
    nlinarith only [hh, mul_nonneg hf.le (sub_nonneg.mpr heh)]
  · unfold sarea
    nlinarith only [mul_pos hc0 (sub_pos.mpr hh), mul_pos hh0 hf]

/-- Doubled area of the upper anchor quadrilateral, in normalized coordinates. -/
theorem upper_area :
    2 * quadArea (0, h) (c, 0) (1, e) (f, 1) = 1 - (h - e) * (c - f) := by
  unfold quadArea sarea
  ring

/-- Three free points in the upper anchor quadrilateral violate its area-one capacity. -/
theorem not_three_upper (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : InCell a h b c e f (X i) .upper) (hj : InCell a h b c e f (X j) .upper)
    (hk : InCell a h b c e f (X k) .upper) : False := by
  have harea : 2 * quadArea (0, h) (c, 0) (1, e) (f, 1) ≤ 1 := by
    rw [upper_area]
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hA.2.2.2.2.2.2.2.1)
      (sub_nonneg.mpr hA.2.2.2.2.2.2.2.2.2))
  have hu := QuadrilateralThree.minTriangleArea_lt_threshold (upper_convex hA)
    (hi : InQuad (X i) (0, h) (c, 0) (1, e) (f, 1))
    (hj : InQuad (X j) (0, h) (c, 0) (1, e) (f, 1))
    (hk : InQuad (X k) (0, h) (c, 0) (1, e) (f, 1)) harea
  have hinj : Function.Injective ![i, j, k] := by
    rw [← List.nodup_ofFn]
    simp [List.ofFn_succ, hij, hik, hjk]
  have hm : 93 / 2000 ≤
      minTriangleArea ![(0, h), (c, 0), (1, e), (f, 1), X i, X j, X k] :=
    min_selected (m := 4) (n := 3) (by decide) hmin ![1, 3, 4, 5] ![i, j, k]
      (by decide) (by decide) hinj _ (by
        rw [Fin.forall_fin_add]
        constructor
        · intro l
          rw [Fin.append_left]
          fin_cases l <;> rfl
        · intro l
          rw [Fin.append_right, Function.comp_apply, sixConfig_freeIndex]
          fin_cases l <;> rfl)
  exact (not_lt_of_ge hm) hu

/-- The upper anchor quadrilateral holds at most two free points. -/
theorem upper_capacity (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X)) :
    cellCount a h b c e f X .upper ≤ 2 := by
  by_contra! hs
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp hs
  exact not_three_upper hA hmin hij hik hjk
    (mem_cellIndices.mp hi) (mem_cellIndices.mp hj) (mem_cellIndices.mp hk)

/-- If the anchor hexagon is the actual hull, each of its two quadrilaterals
contains exactly two free points. -/
theorem counts_of_empty_caps (hA : NAnchors a h b c e f) (hX : ∀ i, InOpenSquare (X i))
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hr : cellCount a h b c e f X .right = 0) (ht : cellCount a h b c e f X .top = 0)
    (hl : cellCount a h b c e f X .left = 0) :
    cellCount a h b c e f X .lower = 2 ∧ cellCount a h b c e f X .upper = 2 := by
  have hL : cellCount a h b c e f X .lower ≤ 2 := lower_capacity hA hX hmin
  have hU := upper_capacity hA hmin
  have hs := cellCount_sum hA hX hmin
  omega

end

end Heilbronn.Ten.SixBoundary
