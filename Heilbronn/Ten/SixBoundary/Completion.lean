module

public import Heilbronn.Ten.SixBoundary
public import Heilbronn.Ten.SixBoundary.SidePairCases
public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Counts
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps
public import Heilbronn.Ten.SixBoundary.TwoLowerTop
public import Heilbronn.Ten.SixBoundary.ExactHull
public import Heilbronn.Ten.SixBoundary.ThreeCaps
public import Heilbronn.Ten.SixBoundary.UpperSidePairTop
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair

/-! The remaining six-contact counts after the exterior and side-pair exclusions. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary

open Nine.SixBoundary (transpose)
open SidePairCases (right_pair_opposite_counts right_pair_lower_top_counts)

theorem two_lower_exterior_capacity {a h b c e f : ℝ} {X : Fin 4 → Point}
    (hA : NAnchors a h b c e f) (hSq : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hL : 2 ≤ cellCount a h b c e f X .lower) :
    let N := cellCount a h b c e f X
    N .right + N .top + N .left ≤ 1 := by
  obtain ⟨hR,hS⟩ := SixBoundary.side_capacities_of_two_lower hA hm hL
  have hT : cellCount a h b c e f X .top ≤ 1 := by
    by_contra! ht
    exact SixBoundary.TwoLowerCaps.not_top_counts hA hSq hm hL ht
  have hRT : cellCount a h b c e f X .right = 0 ∨ cellCount a h b c e f X .top = 0 := by
    by_contra! h
    exact SixBoundary.TwoLowerCaps.not_counts (m := .rightTop) hA hSq hm hL
      (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2)
  have hRL : cellCount a h b c e f X .right = 0 ∨ cellCount a h b c e f X .left = 0 := by
    by_contra! h
    exact SixBoundary.TwoLowerCaps.not_counts (m := .rightLeft) hA hSq hm hL
      (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2)
  have hLT : cellCount a h b c e f X .left = 0 ∨ cellCount a h b c e f X .top = 0 := by
    by_contra! h
    exact SixBoundary.TwoLowerCaps.not_counts (m := .leftTop) hA hSq hm hL
      (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2)
  dsimp only
  omega

/-- The five counts are ordered as lower, upper, right, top, left. -/
abbrev Occupancies := ℕ × ℕ × ℕ × ℕ × ℕ

def occupancies (a h b c e f : ℝ) (X : Fin 4 → Point) : Occupancies :=
  let N := cellCount a h b c e f X
  (N .lower,N .upper,N .right,N .top,N .left)

def remainingCounts : Finset Occupancies :=
  {(0,1,0,3,0),(0,1,1,2,0),
   (0,2,0,2,0),(0,2,1,0,1),(0,2,1,1,0),
   (1,0,0,3,0),(1,0,1,2,0),
   (1,1,0,2,0),(1,1,1,0,1),(1,1,1,1,0),(1,1,2,0,0),(1,2,0,1,0),(1,2,1,0,0)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem small_lower_counts :
    ∀ (k : Fin 2) (j r l : Fin 3) (t : Fin 4),
      l.val ≤ r.val → k.val+j.val+r.val+t.val+l.val = 4 → 0 < k.val+j.val →
      (t.val ≤ 2 ∨ r.val = 0) → (r.val ≤ 1 ∨ l.val = 0) →
      (r.val ≤ 1 ∨ (t.val = 0 ∧ j.val ≤ 1)) →
      (r.val = 0 ∨ t.val = 0 ∨ l.val = 0) →
      (k.val,j.val,r.val,t.val,l.val) ∈ remainingCounts := by decide +kernel

/-- Order the side capacities by transposing the square if needed. -/
theorem cellCount_transpose (a h b c e f : ℝ) (X : Fin 4 → Point) (u : Cell) :
    cellCount b c a h f e (transpose ∘ X) u.transpose = cellCount a h b c e f X u := by
  unfold cellCount
  congr 1
  ext i
  simp only [mem_cellIndices,Function.comp_apply]
  constructor
  · intro hu
    have ht := inCell_transpose hu
    rwa [Cell.transpose_transpose,show transpose (transpose (X i)) = X i from rfl] at ht
  · exact inCell_transpose

set_option maxHeartbeats 1000000 in
theorem remaining_count_catalogue {a h b c e f : ℝ} {X : Fin 4 → Point}
    (ha : NAnchors a h b c e f) (hs : ∀ i, InOpenSquare (X i))
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (ho : cellCount a h b c e f X .left ≤ cellCount a h b c e f X .right) :
    occupancies a h b c e f X ∈ remainingCounts := by
  let N := cellCount a h b c e f X
  have hsq (i : Fin 4) : X i ∈ unitSquare := (hs i).mem
  have hsum : N .lower + N .upper + N .right + N .top + N .left = 4 := cellCount_sum ha hs hm
  have hL : N .lower ≤ 2 := lower_capacity ha hs hm
  have hU : N .upper ≤ 2 := upper_capacity ha hm
  have hHull : 0 < N .lower + N .upper := anchor_hull_occupied ha hs hm
  have hSide : N .right ≤ 2 := (side_capacities ha hm).1
  have ho' : N .left ≤ N .right := ho
  by_cases h2 : 2 ≤ N .lower
  · have he : N .right + N .top + N .left ≤ 1 := two_lower_exterior_capacity ha hsq hm h2
    have hUP : 0 < N .upper := by omega
    have hR : N .right = 0 := Nat.eq_zero_of_not_pos (TwoLowerSide.not_count (u := .right) ha hs hm h2 hUP)
    have hS : N .left = 0 := Nat.eq_zero_of_not_pos (TwoLowerSide.not_count (u := .left) ha hs hm h2 hUP)
    have hT : N .top = 0 := Nat.eq_zero_of_not_pos (TwoLowerTop.not_count ha hsq hm h2 hUP)
    have hu : 2 ≤ N .upper := by omega
    exact (ExactHull.not_counts ha hsq hm h2 hu).elim
  have hT : N .top ≤ 3 := top_capacity ha hm
  have h3 : N .top ≤ 2 ∨ N .right = 0 := by
    by_cases ht : N .top = 3
    · exact Or.inr (counts_of_three_top ha hs hm ht).1
    · left
      omega
  have hr : N .right ≤ 1 ∨ N .left = 0 := by
    by_cases h : 2 ≤ N .right
    · exact Or.inr (Nat.eq_zero_of_not_pos (right_pair_opposite_counts ha hsq hm h))
    · exact Or.inl (by omega)
  have hl : N .lower = 0 ∨ N .right ≤ 1 ∨ N .top = 0 := by
    by_contra! hx
    exact right_pair_lower_top_counts ha hsq hm (Nat.pos_of_ne_zero hx.1) hx.2.1 (Nat.pos_of_ne_zero hx.2.2)
  have hu : N .upper = 0 ∨ N .right ≤ 1 ∨ N .top = 0 := by
    by_contra! hx
    exact UpperSidePairTop.right_not_counts ha hsq hm (Nat.pos_of_ne_zero hx.1)
      hx.2.1 (Nat.pos_of_ne_zero hx.2.2)
  have hc : N .right = 0 ∨ N .top = 0 ∨ N .left = 0 := by
    by_contra! hx
    exact not_three_cap_counts ha hs hm (Nat.pos_of_ne_zero hx.1)
      (Nat.pos_of_ne_zero hx.2.1) (Nat.pos_of_ne_zero hx.2.2)
  have hup : N .right ≤ 1 ∨ N .upper ≤ 1 := by
    by_contra! hx
    exact UpperPairSidePair.right_not_counts ha hsq hm hx.2 hx.1
  have hrt : N .right ≤ 1 ∨ (N .top = 0 ∧ N .upper ≤ 1) := by omega
  have hk : N .lower < 2 := by omega
  have hs' : N .left < 3 := by omega
  exact small_lower_counts ⟨N .lower,hk⟩ ⟨N .upper,by omega⟩ ⟨N .right,by omega⟩
    ⟨N .left,hs'⟩ ⟨N .top,by omega⟩ ho hsum hHull h3 hr hrt hc

def exclusionThreshold (counts : Occupancies) : ℝ :=
  if counts = (1,2,1,0,0) then 93/2000 else Astar

theorem exclusionThreshold_le_Astar (counts : Occupancies) : exclusionThreshold counts ≤ Astar := by
  unfold exclusionThreshold
  split_ifs
  · exact threshold_lt_Astar.le
  · rfl

def ExcludesCounts : Prop :=
  ∀ (a h b c e f : ℝ) (X : Fin 4 → Point), NAnchors a h b c e f → (∀ i, InOpenSquare (X i)) →
    occupancies a h b c e f X ∈ remainingCounts →
      minTriangleArea (sixConfig a h b c e f X) < exclusionThreshold (occupancies a h b c e f X)

theorem minTriangleArea_lt_of_two_upper_right_cases (cases : ExcludesCounts)
    {a h b c e f : ℝ} {X : Fin 4 → Point} (ha : NAnchors a h b c e f)
    (hs : ∀ i, InOpenSquare (X i))
    (hc : occupancies a h b c e f X = (1,2,1,0,0) ∨ occupancies a h b c e f X = (0,2,2,0,0)) :
    minTriangleArea (sixConfig a h b c e f X) < 93/2000 := by
  rcases hc with hc | hc
  · have hm : occupancies a h b c e f X ∈ remainingCounts := by rw [hc]; decide
    simpa [exclusionThreshold,hc] using cases a h b c e f X ha hs hm
  · by_contra! hm
    simp only [occupancies,Prod.mk.injEq] at hc
    exact UpperPairSidePair.right_not_counts ha (fun i => (hs i).mem) hm (by omega) (by omega)

theorem minTriangleArea_lt_of_cases (cases : ExcludesCounts) {a h b c e f : ℝ} {X : Fin 4 → Point}
    (ha : NAnchors a h b c e f) (hs : ∀ i, InOpenSquare (X i)) :
    minTriangleArea (sixConfig a h b c e f X) < Astar := by
  by_contra! hmin
  have hm := threshold_lt_Astar.le.trans hmin
  rcases le_total (cellCount a h b c e f X .left) (cellCount a h b c e f X .right) with horder | horder
  · exact (not_lt_of_ge (le_trans (exclusionThreshold_le_Astar _) hmin))
      (cases a h b c e f X ha hs (remaining_count_catalogue ha hs hm horder))
  · let Y := transpose ∘ X
    have hs' (i : Fin 4) : InOpenSquare (Y i) := ⟨(hs i).2.2.1,(hs i).2.2.2,(hs i).1,(hs i).2.1⟩
    have hmin' : Astar ≤ minTriangleArea (sixConfig b c a h f e Y) := by
      dsimp [Y]
      rwa [minTriangleArea_transpose]
    have ho : cellCount b c a h f e Y .left ≤ cellCount b c a h f e Y .right :=
      (cellCount_transpose a h b c e f X .right).symm ▸ (cellCount_transpose a h b c e f X .left).symm ▸ horder
    exact (not_lt_of_ge (le_trans (exclusionThreshold_le_Astar _) hmin'))
      (cases b c a h f e Y (anchors_transpose ha) hs'
        (remaining_count_catalogue (anchors_transpose ha) hs' (threshold_lt_Astar.le.trans hmin') ho))

end Heilbronn.Ten.SixBoundary
