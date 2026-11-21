module

public import Heilbronn.Ten.OneCorner.Counts
public import Heilbronn.Ten.Construction.Parameters

/-! The exact pentagon and the 32 exterior counts of `C1_EXTERIOR_REDUCTION.md`. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner

section
variable {h c d f : ℝ} {X : Fin 5 → Point}
local notation "P" => config h c d f X
local notation "N" => cellCount h c d f X
local notation "s" => (93 / 1000 : ℝ)

/-- Neither side cap can contain a triple. -/
theorem side_capacities (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93 / 2000 ≤ minTriangleArea P) : N .right ≤ 2 ∧ N .left ≤ 2 := by
  constructor <;> by_contra! hn
  · obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp hn
    exact not_three_right hA hX hm hij hik hjk (mem_cellLabels.mp hi) (mem_cellLabels.mp hj) (mem_cellLabels.mp hk)
  · obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp hn
    exact not_three_left hA hX hm hij hik hjk (mem_cellLabels.mp hi) (mem_cellLabels.mp hj) (mem_cellLabels.mp hk)

/-- If a side cap contains a pair, the lower triangle and the top cap each contain at most one. -/
theorem side_pair_counts (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93 / 2000 ≤ minTriangleArea P) (hs : 2 ≤ N .right ∨ 2 ≤ N .left) :
    N .lower ≤ 1 ∧ N .top ≤ 1 := by
  rcases hs with hr | hl
  · obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hr
    constructor <;> by_contra! hn
    · obtain ⟨k,hk,l,hl,hkl⟩ := Finset.one_lt_card.mp hn
      exact not_two_right_two_lower hA hX hm hij hkl
        (mem_cellLabels.mp hi) (mem_cellLabels.mp hj) (mem_cellLabels.mp hk) (mem_cellLabels.mp hl)
    · obtain ⟨k,hk,l,hl,hkl⟩ := Finset.one_lt_card.mp hn
      exact not_two_right_two_top hA hX hm hij hkl
        (mem_cellLabels.mp hi) (mem_cellLabels.mp hj) (mem_cellLabels.mp hk) (mem_cellLabels.mp hl)
  · obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hl
    constructor <;> by_contra! hn
    · obtain ⟨k,hk,l,hl,hkl⟩ := Finset.one_lt_card.mp hn
      exact not_two_left_two_lower hA hX hm hij hkl
        (mem_cellLabels.mp hi) (mem_cellLabels.mp hj) (mem_cellLabels.mp hk) (mem_cellLabels.mp hl)
    · obtain ⟨k,hk,l,hl,hkl⟩ := Finset.one_lt_card.mp hn
      exact not_two_left_two_top hA hX hm hij hkl
        (mem_cellLabels.mp hi) (mem_cellLabels.mp hj) (mem_cellLabels.mp hk) (mem_cellLabels.mp hl)

/-- The two side caps cannot both contain a pair. -/
theorem not_two_side_pairs (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93 / 2000 ≤ minTriangleArea P) (hr : 2 ≤ N .right) (hl : 2 ≤ N .left) : False := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hr
  obtain ⟨k,hk,l,hl,hkl⟩ := Finset.one_lt_card.mp hl
  obtain ⟨_,_,_,_,_,_,_,hR,_⟩ := right_pair hA hX hm hij (mem_cellLabels.mp hi) (mem_cellLabels.mp hj)
  obtain ⟨_,_,_,_,_,_,_,hL,_⟩ := left_pair hA hX hm hkl (mem_cellLabels.mp hk) (mem_cellLabels.mp hl)
  obtain ⟨hd,hdh,_,hf,hfc,_⟩ := hA
  have hr := hR.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hfc 1) hd.le)
  have hl := hL.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hdh 1) hf.le)
  rcases le_total d f with hd' | hf'
  · have hr' := hr.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hd' 1) hd.le)
    nlinarith only [hr', sq_nonneg (d-1/2)]
  · have hl' := hl.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hf' 1) hf.le)
    nlinarith only [hl', sq_nonneg (f-1/2)]

end

/-- Occupancies in the lower triangle, central quadrilateral, right cap, top cap and left cap. -/
abbrev Occupancies := ℕ × ℕ × ℕ × ℕ × ℕ

def occupancies (h c d f : ℝ) (X : Fin 5 → Point) : Occupancies :=
  (cellCount h c d f X .lower, cellCount h c d f X .central,
    cellCount h c d f X .right, cellCount h c d f X .top, cellCount h c d f X .left)

/-- The literal exterior rows after interchanging the axes if needed. -/
def exteriorRows : Finset Occupancies :=
  {(0,1,1,2,1), (0,1,1,3,0), (0,1,2,1,1), (0,2,0,3,0),
   (0,2,1,1,1), (0,2,1,2,0), (0,2,2,0,1), (0,2,2,1,0),
   (1,0,1,2,1), (1,0,1,3,0), (1,0,2,1,1), (1,1,0,3,0),
   (1,1,1,1,1), (1,1,1,2,0), (1,1,2,0,1), (1,1,2,1,0),
   (1,2,0,2,0), (1,2,1,0,1), (1,2,1,1,0), (1,2,2,0,0),
   (2,0,0,3,0), (2,0,1,1,1), (2,0,1,2,0), (2,1,0,2,0),
   (2,1,1,0,1), (2,1,1,1,0), (2,2,0,1,0), (2,2,1,0,0),
   (3,0,0,2,0), (3,0,1,1,0), (3,1,0,1,0), (3,1,1,0,0)}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem allowed_rows : ∀ (k j r t l : Fin 6),
    k.val + j.val + r.val + t.val + l.val = 5 →
    k.val ≤ 3 → j.val ≤ 2 → r.val ≤ 2 → t.val ≤ 3 → l ≤ r →
    (2 ≤ r.val → k.val ≤ 1 ∧ t.val ≤ 1) →
    ¬ (2 ≤ r.val ∧ 2 ≤ l.val) →
    (3 ≤ t.val → l.val = 0) → (3 ≤ k.val → l.val = 0) →
    (k.val,j.val,r.val,t.val,l.val) = (3,2,0,0,0) ∨
      (k.val,j.val,r.val,t.val,l.val) ∈ exteriorRows := by decide +kernel

/-- The 32 exterior rows and the single exact-pentagon row are exhaustive. -/
theorem count_catalogue {h c d f : ℝ} {X : Fin 5 → Point} (hA : C1Anchors h c d f)
    (hX : ∀ i, X i ∈ unitSquare) (hm : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    (horder : cellCount h c d f X .left ≤ cellCount h c d f X .right) :
    occupancies h c d f X = (3,2,0,0,0) ∨ occupancies h c d f X ∈ exteriorRows := by
  let k := cellCount h c d f X .lower
  let j := cellCount h c d f X .central
  let r := cellCount h c d f X .right
  let t := cellCount h c d f X .top
  let l := cellCount h c d f X .left
  have hsum : k+j+r+t+l = 5 := count_sum hA hX hm
  have hk : k ≤ 3 := lower_capacity hA hX hm
  have hj : j ≤ 2 := central_capacity hA hm
  have hr : r ≤ 2 := (side_capacities hA hX hm).1
  have ht : t ≤ 3 := top_capacity hA hX hm
  have hrl (h : 2 ≤ r) : k ≤ 1 ∧ t ≤ 1 := side_pair_counts hA hX hm (Or.inl h)
  have hno : ¬ (2 ≤ r ∧ 2 ≤ l) := fun h => not_two_side_pairs hA hX hm h.1 h.2
  have ht' (h : 3 ≤ t) : l = 0 := by
    by_contra! hp
    exact three_top_not_both_sides hA hX hm h (Nat.pos_of_ne_zero hp |>.trans_le horder) (Nat.pos_of_ne_zero hp)
  have hk' (h : 3 ≤ k) : l = 0 := by
    by_contra! hp
    exact three_lower_not_both_sides hA hX hm h (Nat.pos_of_ne_zero hp |>.trans_le horder) (Nat.pos_of_ne_zero hp)
  exact allowed_rows ⟨k, by omega⟩ ⟨j, by omega⟩ ⟨r, by omega⟩ ⟨t, by omega⟩
    ⟨l, by omega⟩ hsum hk hj hr ht horder hrl hno ht' hk'

end Heilbronn.Ten.OneCorner
