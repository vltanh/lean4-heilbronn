module

public import Heilbronn.Ten.SixBoundary.Placements
public import Heilbronn.Ten.Corners.EndpointSeven

/-!
# Capacity of the lower anchor region

The lower region `HABC` sits in the virtual triangle with vertices
`H`, `C`, and the origin. The two actual endpoints `H,C` allow the
seven-point endpoint theorem to exclude three free points in that region.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary

open Normalization
open Nine.CornerFamilies (lowerTriangle)
open Nine.SixBoundary (InT0)

/-- Selected distinct anchors and free indices inherit the configuration's minimum area. -/
theorem min_selected {a h b c e f t : ℝ} {X : Fin 4 → Point} {m n : ℕ}
    (hmn : 3 ≤ m + n) (hmin : t ≤ minTriangleArea (sixConfig a h b c e f X))
    (anchors : Fin m → Fin 10) (free : Fin n → Fin 4)
    (ha : ∀ i, (anchors i).val < 6) (hA : Function.Injective anchors)
    (hF : Function.Injective free) (Q : Fin (m + n) → Point)
    (hQ : ∀ i, Q i = sixConfig a h b c e f X (Fin.append anchors (freeIndex ∘ free) i)) :
    t ≤ minTriangleArea Q := by
  refine min_sub hmin Q (Fin.append anchors (freeIndex ∘ free)) hmn ?_ hQ
  exact Fin.append_injective_iff.mpr
    ⟨hA, freeIndex_injective.comp hF, fun i j => (freeIndex_ne_anchor (free j) (ha i)).symm⟩

/-- The free indices belonging to the specified region. -/
noncomputable def cellIndices (a h b c e f : ℝ) (X : Fin 4 → Point) (u : Cell) :
    Finset (Fin 4) :=
  haveI := Classical.decPred (fun i : Fin 4 => InCell a h b c e f (X i) u)
  Finset.univ.filter fun i => InCell a h b c e f (X i) u

@[simp] theorem mem_cellIndices {a h b c e f : ℝ} {X : Fin 4 → Point}
    {u : Cell} {i : Fin 4} :
    i ∈ cellIndices a h b c e f X u ↔ InCell a h b c e f (X i) u := by
  classical
  simp [cellIndices]

/-- The virtual lower triangle maps into the normalized lower half-square. -/
theorem image_mem_lowerTriangle {h c : ℝ} {Y : Point}
    (hh : 0 < h) (hc : 0 < c) (hY : InT0 h c Y) :
    affineMap 0 (-1 / h) (1 / c) 0 1 0 Y ∈ lowerTriangle := by
  rcases hY with ⟨hx, hy, hd⟩
  have hs : c * Y.2 + h * Y.1 ≤ h * c := by
    change 0 ≤ sarea (c, 0) (0, h) Y at hd
    unfold sarea at hd
    nlinarith only [hd]
  have hdiv : Y.1 / c ≤ 1 - Y.2 / h := by
    rw [show (1 : ℝ) - Y.2 / h = (h - Y.2) / h by rw [sub_div, div_self hh.ne']]
    apply (le_div_iff₀ hh).2
    have hm : Y.1 / c * h ≤ (h * c - c * Y.2) / c :=
      (le_div_iff₀ hc).2 (by
        rw [mul_assoc, mul_comm h c, ← mul_assoc, div_mul_cancel₀ _ hc.ne']
        nlinarith only [hs])
    have he : (h * c - c * Y.2) / c = h - Y.2 := by
      rw [mul_comm c Y.2, sub_div, mul_div_cancel_right₀ _ hc.ne',
        mul_div_cancel_right₀ _ hc.ne']
    rwa [he] at hm
  have hcoords : affineMap 0 (-1 / h) (1 / c) 0 1 0 Y = (1 - Y.2 / h, Y.1 / c) := by
    unfold affineMap
    apply Prod.ext <;> simp only <;> ring
  rw [hcoords]
  exact ⟨div_nonneg hx hc.le, hdiv, sub_le_self _ (div_nonneg hy hh.le)⟩

/-- Three distinct free points cannot all be inside the lower quadrilateral. -/
theorem not_three_lower_closed {a h b c e f : ℝ} {X : Fin 4 → Point}
    (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : InCell a h b c e f (X i) .lower)
    (hj : InCell a h b c e f (X j) .lower)
    (hk : InCell a h b c e f (X k) .lower) : False := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, _, _, _, _⟩ := hA
  have hh0 := ha.trans hah
  have hc0 := hb.trans hbc
  let Q : Fin 7 → Point := ![(0, h), (c, 0), (0, a), (b, 0), X i, X j, X k]
  let sel : Fin 7 → Fin 10 := ![1, 3, 0, 2, freeIndex i, freeIndex j, freeIndex k]
  have hinj : Function.Injective sel := by
    rw [← List.nodup_ofFn]
    simp [sel, List.ofFn_succ,
      (freeIndex_ne_anchor _ (show (0 : Fin 10).val < 6 by decide)).symm,
      (freeIndex_ne_anchor _ (show (1 : Fin 10).val < 6 by decide)).symm,
      (freeIndex_ne_anchor _ (show (2 : Fin 10).val < 6 by decide)).symm,
      (freeIndex_ne_anchor _ (show (3 : Fin 10).val < 6 by decide)).symm,
      freeIndex_injective.eq_iff, hij, hik, hjk]
  have hs := min_sub hmin Q sel (by decide) hinj (fun l => by
    fin_cases l <;> first | rfl | simp [Q, sel])
  have hinside (Y : Point) (hY : Y ∈ unitSquare) (hL : InCell a h b c e f Y .lower) :
      InT0 h c Y :=
    ⟨hY.1, hY.2.2.1, hL.2.2.2.le⟩
  have hQ (l : Fin 7) : InT0 h c (Q l) := by
    fin_cases l
    · refine ⟨le_rfl, hh0.le, ?_⟩
      change 0 ≤ sarea (c, 0) (0, h) (0, h)
      unfold sarea
      ring_nf
      exact le_rfl
    · refine ⟨hc0.le, le_rfl, ?_⟩
      change 0 ≤ sarea (c, 0) (0, h) (c, 0)
      unfold sarea
      ring_nf
      exact le_rfl
    · refine ⟨le_rfl, ha.le, ?_⟩
      change 0 ≤ sarea (c, 0) (0, h) (0, a)
      unfold sarea
      nlinarith only [mul_pos hc0 (sub_pos.mpr hah)]
    · refine ⟨hb.le, le_rfl, ?_⟩
      change 0 ≤ sarea (c, 0) (0, h) (b, 0)
      unfold sarea
      nlinarith only [mul_pos hh0 (sub_pos.mpr hbc)]
    · exact hinside _ (hX i) hi
    · exact hinside _ (hX j) hj
    · exact hinside _ (hX k) hk
  let T := affineMap 0 (-1 / h) (1 / c) 0 1 0
  have hT (l : Fin 7) : (T ∘ Q) l ∈ lowerTriangle :=
    image_mem_lowerTriangle hh0 hc0 (hQ l)
  have hH : (T ∘ Q) 0 = (0, 0) := by
    change affineMap 0 (-1 / h) (1 / c) 0 1 0 (0, h) = (0, 0)
    ext
    all_goals simp [affineMap]
    field_simp
    ring
  have hC : (T ∘ Q) 1 = (1, 1) := by
    change affineMap 0 (-1 / h) (1 / c) 0 1 0 (c, 0) = (1, 1)
    ext
    all_goals simp [affineMap]
    field_simp
  have hu := EndpointSeven.endpoint_seven (T ∘ Q) hT 0 1 hH hC
  have hprod : 0 < h * c := mul_pos hh0 hc0
  have hdet : |(0 : ℝ) * 0 - (-1 / h) * (1 / c)| = 1 / (h * c) := by
    rw [show (0 : ℝ) * 0 - (-1 / h) * (1 / c) = 1 / (h * c) by
      field_simp; ring, abs_of_pos (div_pos one_pos hprod)]
  change minTriangleArea (affineMap 0 (-1 / h) (1 / c) 0 1 0 ∘ Q) < 93 / 2000 at hu
  rw [minTriangleArea_affineMap, hdet, div_mul_eq_mul_div, one_mul,
    div_lt_iff₀ hprod] at hu
  have hprod1 : h * c ≤ 1 := by
    simpa using mul_le_mul hh.le hc.le hc0.le zero_le_one
  nlinarith only [hs, hu,
    mul_le_mul_of_nonneg_left hprod1 (by norm_num : (0 : ℝ) ≤ 93 / 2000)]

/-- Three distinct free points of family N6 cannot all be inside the lower quadrilateral. -/
theorem not_three_lower {a h b c e f : ℝ} {X : Fin 4 → Point}
    (hA : NAnchors a h b c e f) (hX : ∀ i, InOpenSquare (X i))
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : InCell a h b c e f (X i) .lower)
    (hj : InCell a h b c e f (X j) .lower)
    (hk : InCell a h b c e f (X k) .lower) : False :=
  not_three_lower_closed hA (fun i => ⟨(hX i).1.le, (hX i).2.1.le,
    (hX i).2.2.1.le, (hX i).2.2.2.le⟩) hmin hij hik hjk hi hj hk

/-- At the competitive clearance, the lower quadrilateral holds at most two free points. -/
theorem lower_capacity {a h b c e f : ℝ} {X : Fin 4 → Point}
    (hA : NAnchors a h b c e f) (hX : ∀ i, InOpenSquare (X i))
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X)) :
    (cellIndices a h b c e f X .lower).card ≤ 2 := by
  by_contra! hs
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp hs
  exact not_three_lower hA hX hmin hij hik hjk
    (mem_cellIndices.mp hi) (mem_cellIndices.mp hj) (mem_cellIndices.mp hk)

end Heilbronn.Ten.SixBoundary
