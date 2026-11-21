module

public import Heilbronn.Ten.SixBoundary.Exterior

/-!
# Six-contact placement counts

The five cells partition the free points. The exterior endpoint bounds
and the lower-region capacity restrict the possible count tuples.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary

open Normalization
open scoped BigOperators

/-- Number of free points in a cell of the six-contact configuration. -/
abbrev cellCount (a h b c e f : ℝ) (X : Fin 4 → Point) (u : Cell) : ℕ :=
  (cellIndices a h b c e f X u).card

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}

local notation "N" => cellCount a h b c e f X

/-- The five cells account for all four free points. -/
theorem cellCount_sum (hA : NAnchors a h b c e f) (hX : ∀ i, InOpenSquare (X i))
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X)) :
    N .lower + N .upper + N .right + N .top + N .left = 4 := by
  classical
  choose u hu huniq using fun i => free_placement hA hmin i (hX i)
  have hf (v : Cell) : Finset.univ.filter (fun i : Fin 4 => u i = v) =
      cellIndices a h b c e f X v := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cellIndices]
    exact ⟨fun h => h ▸ hu i, fun h => (huniq i v h).symm⟩
  have hsum := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin 4))
    (Finset.univ : Finset Cell) u
  simp only [hf, Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at hsum
  rw [show (Finset.univ : Finset Cell) = {.lower, .upper, .right, .top, .left} from rfl] at hsum
  simpa [Finset.sum_insert, Cell.lower, Cell.upper, Cell.right, Cell.top, Cell.left,
    add_assoc] using hsum

/-- The right and left exterior caps each hold at most two free points. -/
theorem side_capacities (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X)) :
    N .right ≤ 2 ∧ N .left ≤ 2 := by
  constructor
  · by_contra! hn
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp hn
    exact not_three_right hA hmin hij hik hjk
      (mem_cellIndices.mp hi) (mem_cellIndices.mp hj) (mem_cellIndices.mp hk)
  · by_contra! hn
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp hn
    exact not_three_left hA hmin hij hik hjk
      (mem_cellIndices.mp hi) (mem_cellIndices.mp hj) (mem_cellIndices.mp hk)

/-- The top exterior cap holds at most three free points. -/
theorem top_capacity (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X)) :
    N .top ≤ 3 := by
  by_contra! hn
  have he : (Finset.univ : Finset (Fin 4)) = cellIndices a h b c e f X .top :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hn)).symm
  exact not_all_top hA hmin fun i => mem_cellIndices.mp (he ▸ Finset.mem_univ i)

/-- The two side caps cannot both have two free points. -/
theorem not_side_counts_two (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hr : 2 ≤ N .right) (hl : 2 ≤ N .left) : False := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hr
  obtain ⟨k, hk, l, hL, hkl⟩ := Finset.one_lt_card.mp hl
  exact not_two_in_each_side hA hmin hij hkl (mem_cellIndices.mp hi)
    (mem_cellIndices.mp hj) (mem_cellIndices.mp hk) (mem_cellIndices.mp hL)

/-- Three top-cap points leave both side caps empty and one point in the anchor hull. -/
theorem counts_of_three_top (hA : NAnchors a h b c e f) (hX : ∀ i, InOpenSquare (X i))
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (ht : N .top = 3) : N .right = 0 ∧ N .left = 0 ∧ N .lower + N .upper = 1 := by
  have ht' : 2 < N .top := by omega
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp ht'
  have hr : N .right = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    exact not_three_top_and_right hA hmin hij hik hjk (mem_cellIndices.mp hi)
      (mem_cellIndices.mp hj) (mem_cellIndices.mp hk) (hX l) (mem_cellIndices.mp hl)
  have hl : N .left = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hL
    exact not_three_top_and_left hA hmin hij hik hjk (mem_cellIndices.mp hi)
      (mem_cellIndices.mp hj) (mem_cellIndices.mp hk) (hX l) (mem_cellIndices.mp hL)
  have hs := cellCount_sum hA hX hmin
  exact ⟨hr, hl, by omega⟩

end

end Heilbronn.Ten.SixBoundary
