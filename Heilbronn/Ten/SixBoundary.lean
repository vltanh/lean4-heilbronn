module

public import Heilbronn.Ten.SixBoundary.UpperCapacity
public import Heilbronn.Ten.SixBoundary.LowerCoordinateBounds
public import Heilbronn.Ten.SixBoundary.SidePair
public import Heilbronn.Ten.SixBoundary.ThreeCaps

/-!
# Six-contact reductions

Count constraints for the normalized six-contact family at the
rational clearance used for the placement arguments.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary

open Normalization

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}

local notation "N" => cellCount a h b c e f X

/-- A pair in a side cap rules out a pair in the top cap. -/
theorem not_side_pair_top_pair (hA : NAnchors a h b c e f) (hX : ∀ i, InOpenSquare (X i))
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (ht : 2 ≤ N .top) : N .right ≤ 1 ∧ N .left ≤ 1 := by
  obtain ⟨k, hk, l, hl, hkl⟩ := Finset.one_lt_card.mp ht
  constructor
  · by_contra! hs
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hs
    exact not_two_right_two_top hA hmin hij hkl (hX i) (hX j) (mem_cellIndices.mp hi)
      (mem_cellIndices.mp hj) (mem_cellIndices.mp hk) (mem_cellIndices.mp hl)
  · by_contra! hs
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hs
    exact not_two_left_two_top hA hmin hij hkl (hX i) (hX j) (mem_cellIndices.mp hi)
      (mem_cellIndices.mp hj) (mem_cellIndices.mp hk) (mem_cellIndices.mp hl)

/-- At least one free point lies inside the actual anchor hexagon. -/
theorem anchor_hull_occupied (hA : NAnchors a h b c e f) (hX : ∀ i, InOpenSquare (X i))
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X)) :
    0 < N .lower + N .upper := by
  have hsum := cellCount_sum hA hX hmin
  obtain ⟨hr, hl⟩ := side_capacities hA hmin
  have ht := top_capacity hA hmin
  have hp : ¬ (2 ≤ N .right ∧ 2 ≤ N .left) := fun h => not_side_counts_two hA hmin h.1 h.2
  have htriple : ¬ (0 < N .right ∧ 0 < N .top ∧ 0 < N .left) :=
    fun h => not_three_cap_counts hA hX hmin h.1 h.2.1 h.2.2
  by_cases ht₃ : N .top = 3
  · exact (counts_of_three_top hA hX hmin ht₃).2.2.symm ▸ Nat.one_pos
  by_cases ht₂ : 2 ≤ N .top
  · obtain ⟨hr₁, hl₁⟩ := not_side_pair_top_pair hA hX hmin ht₂
    omega
  omega

end

end Heilbronn.Ten.SixBoundary
