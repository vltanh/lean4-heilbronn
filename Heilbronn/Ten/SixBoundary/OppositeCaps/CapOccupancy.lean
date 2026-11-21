module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.Ears
public import Heilbronn.Ten.EightBoundary.LineCatalogue

/-! The four-vertex cap cannot contain both free points in the contact hull. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)
open Nine.RadialCatalogue (InPolygon)
open EightBoundary (sarea_nonneg_of_hull)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "T" => sixConfig a h b c e f X

theorem vertexIndex_injective : Function.Injective vertexIndex := by decide +kernel

theorem Placement.chord_ne (p : Placement a h b c e f X) {i j : Fin 8} (hij : i ≠ j)
    (k : Fin 2) : sarea (V i) (V j) (X ⟨k,by omega⟩) ≠ 0 := by
  have ht : ∀ (k : Fin 2) (i : Fin 8), vertexIndex i ≠ freeIndex ⟨k,by omega⟩ := by
    decide +kernel
  have hm := sarea_ne_zero_of_min_pos ((by norm_num : (0:ℝ)<93/2000).trans_le p.clearance)
    (vertexIndex i) (vertexIndex j) (freeIndex ⟨k,by omega⟩)
    (vertexIndex_injective.ne hij) (ht k j) (ht k i)
  simpa only [vertexIndex_apply,sixConfig_freeIndex] using hm

/-- The cyclic indexing exposes all triangles of the actual octagon in their positive order. -/
theorem Placement.cyclic_area_pos (p : Placement a h b c e f X) (i : Fin 8)
    {j k : Fin 8} (hj : 0 < j) (hjk : j < k) : 0 < sarea (V i) (V (i+j)) (V (i+k)) := by
  have hp := Nine.RadialCatalogue.IsConvexPolygon.cyc_pos p.convex i.val j.val k.val
    (show 0 < j.val from hj) (show j.val < k.val from hjk) k.isLt
  have hi : Fin.ofNat 8 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [hi,show Fin.ofNat 8 (i.val+j.val) = i+j from rfl,
    show Fin.ofNat 8 (i.val+k.val) = i+k from rfl] using hp

theorem Placement.vertex_edge_nonneg (p : Placement a h b c e f X) (i j : Fin 8) :
    0 ≤ sarea (V i) (V (i+1)) (V j) := by
  by_cases h₀ : j = i
  · rw [h₀,sarea_self₁₃]
  by_cases h₁ : j = i+1
  · rw [h₁,sarea_self₂₃]
  let k := j-i
  have e₀ : i+k = j := by dsimp [k]; abel
  have hk : (1:Fin 8) < k := by
    by_contra! h
    have h' : k.val ≤ 1 := h
    rcases (show k.val = 0 ∨ k.val = 1 by omega) with h' | h'
    · have he : k = 0 := Fin.ext h'
      rw [he,add_zero] at e₀
      exact h₀ e₀.symm
    · have he : k = 1 := Fin.ext h'
      rw [he] at e₀
      exact h₁ e₀.symm
  exact e₀ ▸ (p.cyclic_area_pos i (by decide : (0:Fin 8)<1) hk).le

/-- A lower-cell point also lies strictly inside the actual expanded octagon. -/
theorem Placement.lower_in_octagon (p : Placement a h b c e f X) (j : Fin 2)
    (hj : InCell a h b c e f (X ⟨j,by omega⟩) .lower) :
    InPolygon V (X ⟨j,by omega⟩) := by
  let Y := X (⟨j,by omega⟩ : Fin 4)
  have hline : sarea (0,h) (b,0) Y ≠ 0 := p.chord_ne (i := 7) (j := 1) (by decide) j
  have hm (i k l : Fin 8) (hY : Y ∈ convexHull ℝ ({V i,V k,V l} : Set Point)) :
      InPolygon V Y := by
    intro m
    rw [finRotate_apply]
    apply lt_of_le_of_ne _ (p.chord_ne (i := m) (j := m+1) (by fin_cases m <;> decide) j).symm
    apply sarea_nonneg_of_hull hY
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> apply p.vertex_edge_nonneg
  rcases lt_or_gt_of_ne hline with hn | hp
  · apply hm 7 0 1
    apply mem_convexHull_of_inTriangle
    exact ⟨hj.1,hj.2.1,by
      change 0 < sarea (b,0) (0,h) Y
      rw [sarea_swap₁₂]
      exact neg_pos.mpr hn⟩
  · exact hm 7 1 2 (mem_convexHull_of_inTriangle ⟨hp,hj.2.2.1,hj.2.2.2⟩)

/-- Any triangle of the actual octagon costs three clearances if occupied. -/
theorem Placement.one_triangle_cost (p : Placement a h b c e f X) {i j k : Fin 8}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (m : Fin 2)
    (hm : InTriangle (X ⟨m,by omega⟩) (V i) (V j) (V k)) :
    279/1000 ≤ sarea (V i) (V j) (V k) := by
  let l : Fin 4 := ⟨m,by omega⟩
  have ht : ∀ (i : Fin 8) (m : Fin 2), vertexIndex i ≠ freeIndex ⟨m,by omega⟩ := by
    decide +kernel
  have hmin : 93/2000 ≤ minTriangleArea ![V i,V j,V k,X l] := by
    apply min_sub p.clearance _ ![vertexIndex i,vertexIndex j,vertexIndex k,freeIndex l] (by decide)
    · rw [← List.nodup_ofFn]
      simp [List.ofFn_succ,vertexIndex_injective.ne hij,vertexIndex_injective.ne hik,
        vertexIndex_injective.ne hjk,ht i m,ht j m,ht k m,l]
    · intro n
      fin_cases n
      · exact (vertexIndex_apply i).symm
      · exact (vertexIndex_apply j).symm
      · exact (vertexIndex_apply k).symm
      · exact (sixConfig_freeIndex a h b c e f X l).symm
  have hl := ThresholdCosts.triangle_one (Or.inl hm) hmin
  rw [abs_of_pos (inTri_pos hm)] at hl
  norm_num at hl ⊢
  exact hl

theorem Placement.two_triangle_cost (p : Placement a h b c e f X) {i j k : Fin 8}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hP : InTriangle (X 0) (V i) (V j) (V k))
    (hQ : InTriangle (X 1) (V i) (V j) (V k)) :
    347/500 ≤ sarea (V i) (V j) (V k) := by
  have ht : ∀ i : Fin 8, vertexIndex i ≠ 6 ∧ vertexIndex i ≠ 7 := by decide +kernel
  have hm : 93/2000 ≤ minTriangleArea ![V i,V j,V k,X 0,X 1] := by
    apply min_sub p.clearance _ ![vertexIndex i,vertexIndex j,vertexIndex k,6,7] (by decide)
    · rw [← List.nodup_ofFn]
      simp [List.ofFn_succ,vertexIndex_injective.ne hij,vertexIndex_injective.ne hik,
        vertexIndex_injective.ne hjk,(ht i).1,(ht i).2,(ht j).1,(ht j).2,(ht k).1,(ht k).2]
    · intro m
      fin_cases m
      · exact (vertexIndex_apply i).symm
      · exact (vertexIndex_apply j).symm
      · exact (vertexIndex_apply k).symm
      · rfl
      · rfl
  have hl := ThresholdCosts.triangle_two (Or.inl hP) (Or.inl hQ) hm
  rw [abs_of_pos (inTri_pos hP)] at hl
  norm_num at hl ⊢
  exact hl

/-- The empty adjacent ear forces both occupants into the complementary triangle. -/
theorem Placement.not_two_in_cap (p : Placement a h b c e f X)
    (hr : (X 2).1 < 1) (hk : (X 3).2 < 1) (i : Fin 8)
    (hP : InQuad (X 0) (V i) (V (i+1)) (V (i+2)) (V (i+3)))
    (hQ : InQuad (X 1) (V i) (V (i+1)) (V (i+2)) (V (i+3))) : False := by
  let I := V i
  let J := V (i+1)
  let K := V (i+2)
  let L := V (i+3)
  have hcap := p.cap_area i
  change 2*quadArea I J K L < 787/1000 at hcap
  have add1 : i+1+1 = i+2 := by simp only [add_assoc,show (1:Fin 8)+1=2 by decide]
  have add2 : i+2+1 = i+3 := by rw [add_assoc]; rfl
  have add3 : i+1+1+1 = i+3 := add1 ▸ add2
  have hE₁ : (93/1000 : ℝ) ≤ sarea I J K := by
    simpa only [earArea,add1] using p.ear_clearance i
  have hE₂ : (93/1000 : ℝ) ≤ sarea J K L := by
    simpa only [earArea,add1,add2,add3] using p.ear_clearance (i+1)
  have hI : (i:Fin 8) ≠ i+1 := by fin_cases i <;> decide
  have hsep {k l : Fin 2}
      (hp : InTriangle (X ⟨k,by omega⟩) I J K)
      (hq : InTriangle (X ⟨l,by omega⟩) J K L) : False := by
    apply p.not_distinct_occupied_ears hr hk hI
    · exact p.occupied_ear i ⟨k,by omega⟩ k.isLt (by simpa only [add1] using hp)
    · exact p.occupied_ear (i+1) ⟨l,by omega⟩ l.isLt (by simpa only [add1,add2,add3] using hq)
  by_cases ho : ∃ k : Fin 2, InTriangle (X ⟨k,by omega⟩) I J K
  · obtain ⟨j,hj⟩ := ho
    have out (l : Fin 2) (hl : InQuad (X ⟨l,by omega⟩) I J K L) :
        InTriangle (X ⟨l,by omega⟩) I J L := by
      have hn : sarea J L (X ⟨l,by omega⟩) ≠ 0 :=
        p.chord_ne (i := i+1) (j := i+3) (by fin_cases i <;> decide) l
      rcases lt_or_gt_of_ne hn with ha | ha
      · exfalso
        exact hsep hj ⟨hl.2.1,hl.2.2.1,by rw [sarea_swap₁₂]; exact neg_pos.mpr ha⟩
      · exact ⟨hl.1,ha,hl.2.2.2⟩
    have ht := p.two_triangle_cost (i := i) (j := i+1) (k := i+3) hI
      (by fin_cases i <;> decide) (by fin_cases i <;> decide) (out 0 hP) (out 1 hQ)
    change (347/500 : ℝ) ≤ sarea I J L at ht
    have he : 2*quadArea I J K L = sarea I J L+sarea J K L := by unfold quadArea sarea; ring
    linarith only [hcap,ht,hE₂,he]
  · have out (l : Fin 2) (hl : InQuad (X ⟨l,by omega⟩) I J K L) :
        InTriangle (X ⟨l,by omega⟩) I K L := by
      have hn : sarea I K (X ⟨l,by omega⟩) ≠ 0 :=
        p.chord_ne (i := i) (j := i+2) (by fin_cases i <;> decide) l
      rcases lt_or_gt_of_ne hn with ha | ha
      · exact (ho ⟨l,hl.1,hl.2.1,by rw [sarea_swap₁₂]; exact neg_pos.mpr ha⟩).elim
      · exact ⟨ha,hl.2.2.1,hl.2.2.2⟩
    have ht := p.two_triangle_cost (i := i) (j := i+2) (k := i+3)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
      (out 0 hP) (out 1 hQ)
    change (347/500 : ℝ) ≤ sarea I K L at ht
    unfold quadArea at hcap
    linarith only [hcap,ht,hE₁]

end Heilbronn.Ten.SixBoundary.OppositeCaps
