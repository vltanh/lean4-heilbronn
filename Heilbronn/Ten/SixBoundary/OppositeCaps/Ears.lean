module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CapAreas
public import Heilbronn.Ten.SixBoundary.Octagon
public import Heilbronn.Ten.Hulls.ThresholdCosts

/-! Cubic turn bounds and the occupancy of the actual octagon's ears. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open scoped BigOperators
open ConvexTurns
open Nine.SixBoundaryTwoSideUpper (octagonXY)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "R" => X 2
local notation "S" => X 3
local notation "V" => octagonXY a h b c e f R S
local notation "Q" => sixConfig a h b c e f X
local notation "s" => (93/1000 : ℝ)

/-- Actual configuration indices of the eight vertices in cyclic order. -/
def vertexIndex : Fin 8 → Fin 10 := ![0,2,3,8,4,5,9,1]

theorem vertexIndex_apply (i : Fin 8) : Q (vertexIndex i) = V i := by
  fin_cases i <;> rfl

def earArea (a h b c e f : ℝ) (X : Fin 4 → Point) (i : Fin 8) : ℝ :=
  let v := octagonXY a h b c e f (X 2) (X 3)
  sarea (v i) (v (i+1)) (v (i+1+1))

local notation "ear" => earArea a h b c e f X

theorem Placement.ear_pos (p : Placement a h b c e f X) (i : Fin 8) : 0 < ear i := by
  fin_cases i
  · exact p.convex 0 1 2 (by decide) (by decide)
  · exact p.convex 1 2 3 (by decide) (by decide)
  · exact p.convex 2 3 4 (by decide) (by decide)
  · exact p.convex 3 4 5 (by decide) (by decide)
  · exact p.convex 4 5 6 (by decide) (by decide)
  · exact p.convex 5 6 7 (by decide) (by decide)
  · change 0 < sarea (V 6) (V 7) (V 0)
    rw [sarea_cycle (V 0) (V 6) (V 7)]
    exact p.convex 0 6 7 (by decide) (by decide)
  · change 0 < sarea (V 7) (V 0) (V 1)
    rw [sarea_cycle (V 1) (V 7) (V 0),sarea_cycle (V 0) (V 1) (V 7)]
    exact p.convex 0 1 7 (by decide) (by decide)

theorem Placement.ear_clearance (p : Placement a h b c e f X) (i : Fin 8) : s ≤ ear i := by
  have hs := two_le_abs (area_of_le_min p.clearance (vertexIndex i) (vertexIndex (i+1))
    (vertexIndex (i+1+1)) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    (by fin_cases i <;> decide))
  simp only [vertexIndex_apply] at hs
  change 2*(93/2000) ≤ |ear i| at hs
  rw [abs_of_pos (p.ear_pos i)] at hs
  linarith only [hs]

private def edge (p q : Point) : Point := (q.1-p.1,q.2-p.2)

private theorem cross_edge (A B C : Point) : cross (edge A B) (edge B C) = sarea A B C := by
  unfold edge cross sarea
  ring

/-- The actual octagon has total cubic-root ear weight at most four. -/
theorem Placement.ear_weights (p : Placement a h b c e f X) (hr : R.1 < 1) (hk : S.2 < 1)
    (weights : Fin 8 → ℝ) (hw : ∀ i, 0 ≤ weights i) (hb : ∀ i, (weights i)^3 ≤ ear i) :
    (∑ i, weights i) ≤ 4 := by
  obtain ⟨ha,hah,hh,hb₀,hbc,hc,hae,heh,hbf,hfc⟩ := p.anchors
  obtain ⟨hrc,hwr,hwe⟩ := p.right_orders
  obtain ⟨hjs,hjf,hkh⟩ := p.left_orders
  let v : Fin 8 → Point := fun i => edge (V i) (V (i+1))
  have hdir : EightEdgeDirections v := by
    constructor <;> constructor
    · change 0 < b-0; simpa only [sub_zero] using hb₀
    · change 0-a < 0; simpa only [zero_sub,neg_neg_iff_pos] using ha
    · exact sub_pos.mpr hbc
    · exact sub_self (0:ℝ)
    · exact sub_pos.mpr hrc
    · change 0 < R.2-0; simpa only [sub_zero] using hwr
    · exact sub_pos.mpr hr
    · exact sub_pos.mpr hwe
    · exact sub_neg.mpr (hfc.trans_lt hc)
    · exact sub_pos.mpr (heh.trans_lt hh)
    · exact sub_neg.mpr hjf
    · exact sub_neg.mpr hk
    · change 0-S.1 < 0; simpa only [zero_sub,neg_neg_iff_pos] using hjs
    · exact sub_neg.mpr hkh
    · exact sub_self (0:ℝ)
    · exact sub_neg.mpr hah
  have hx : ∑ i, |(v i).1| ≤ 2 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change |b-0| + (|c-b| + (|R.1-c| + (|1-R.1| + (|f-1| +
      (|S.1-f| + (|0-S.1| + |(0:ℝ)-0|)))))) ≤ 2
    rw [abs_of_pos (show 0 < b-0 from hdir.edge0.1),abs_of_pos (sub_pos.mpr hbc),
      abs_of_pos (sub_pos.mpr hrc),abs_of_pos (sub_pos.mpr hr),
      abs_of_neg (sub_neg.mpr (hfc.trans_lt hc)),abs_of_neg (sub_neg.mpr hjf),
      abs_of_neg (show 0-S.1 < 0 from hdir.edge6.1),sub_self,abs_zero]
    linarith
  have hy : ∑ i, |(v i).2| ≤ 2 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change |0-a| + (|(0:ℝ)-0| + (|R.2-0| + (|e-R.2| + (|1-e| +
      (|S.2-1| + (|h-S.2| + |a-h|)))))) ≤ 2
    rw [abs_of_neg (show 0-a < 0 from hdir.edge0.2),sub_self,abs_zero,
      abs_of_pos (show 0 < R.2-0 from hdir.edge2.2),abs_of_pos (sub_pos.mpr hwe),
      abs_of_pos (sub_pos.mpr (heh.trans_lt hh)),abs_of_neg (sub_neg.mpr hk),
      abs_of_neg (sub_neg.mpr hkh),abs_of_neg (sub_neg.mpr hah)]
    linarith
  apply octagon_turn_sum weights hdir hx hy hw
  intro i
  change (weights i)^3 ≤ cross (edge (V i) (V (i+1))) (edge (V (i+1)) (V (i+1+1)))
  rw [cross_edge]
  exact hb i

private theorem ear_selection :
    ∀ (i : Fin 8) (j : Fin 2), Function.Injective
      ![vertexIndex i,vertexIndex (i+1),vertexIndex (i+1+1),freeIndex ⟨j,by omega⟩] := by
  decide +kernel

/-- One further point inside an ear gives three times the doubled clearance. -/
theorem Placement.occupied_ear (p : Placement a h b c e f X) (i : Fin 8) (j : Fin 4)
    (hj : j.val < 2) (hin : InTriangle (X j) (V i) (V (i+1)) (V (i+1+1))) :
    279/1000 ≤ ear i := by
  have hm : 93/2000 ≤ minTriangleArea ![V i,V (i+1),V (i+1+1),X j] := by
    apply min_sub p.clearance _ ![vertexIndex i,vertexIndex (i+1),vertexIndex (i+1+1),freeIndex j] (by decide)
    · exact ear_selection i ⟨j,hj⟩
    · intro k
      fin_cases k
      · exact (vertexIndex_apply i).symm
      · exact (vertexIndex_apply (i+1)).symm
      · exact (vertexIndex_apply (i+1+1)).symm
      · exact (sixConfig_freeIndex a h b c e f X j).symm
  have hl := ThresholdCosts.triangle_one (Or.inl hin) hm
  change 3*s ≤ |ear i| at hl
  rw [abs_of_pos (p.ear_pos i)] at hl
  norm_num at hl
  exact hl

/-- Two distinct ears cannot each contain a further point. -/
theorem Placement.not_distinct_occupied_ears (p : Placement a h b c e f X)
    (hr : R.1 < 1) (hk : S.2 < 1) {i j : Fin 8} (hij : i ≠ j)
    (hi : 279/1000 ≤ ear i) (hj : 279/1000 ≤ ear j) : False := by
  let weights (l : Fin 8) : ℝ := if l = i ∨ l = j then 653/1000 else 453/1000
  have hw (l : Fin 8) : 0 ≤ weights l := by unfold weights; split_ifs <;> norm_num
  have hb (l : Fin 8) : (weights l)^3 ≤ ear l := by
    unfold weights
    split_ifs with h₀
    · rcases h₀ with rfl | rfl
      · nlinarith only [hi]
      · nlinarith only [hj]
    · nlinarith only [p.ear_clearance l]
  have hs := p.ear_weights hr hk weights hw hb
  have hsum : (∑ l, weights l) = 4024/1000 := by
    fin_cases i <;> fin_cases j <;>
      first | (exfalso; exact hij rfl) | norm_num [weights,Fin.sum_univ_succ]
  rw [hsum] at hs
  norm_num at hs

end Heilbronn.Ten.SixBoundary.OppositeCaps
