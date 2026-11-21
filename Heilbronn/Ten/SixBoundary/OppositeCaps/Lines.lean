module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CapOccupancy

/-! The two crossed edges and the long arcs of the actual octagon. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open EightBoundary
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.RadialCatalogue (InPolygon)
open Nine.QuadrilateralHull (InQuad)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)

theorem Placement.upper_in_radial_octagon (p : Placement a h b c e f X) (i : Fin 4)
    (hi : InCell a h b c e f (X i) .upper) : InPolygon V (X i) := by
  intro j
  rw [finRotate_apply]
  exact p.upper_in_octagon i hi j

theorem Placement.line_ne (p : Placement a h b c e f X) (i : Fin 8) :
    sarea (X 0) (X 1) (V i) ≠ 0 := by
  have hm := sarea_ne_zero_of_min_pos ((by norm_num : (0:ℝ)<93/2000).trans_le p.clearance)
    6 7 (vertexIndex i) (by decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  rw [vertexIndex_apply] at hm
  exact hm

/-- The oriented crossings, with all vertex signs determined by the two arcs. -/
structure Crossings (v : Fin 8 → Point) (O P : Point) (i j : Fin 8) : Prop where
  start_pos : 0 < sarea O P (v i)
  start_next_neg : sarea O P (v (i+1)) < 0
  finish_neg : sarea O P (v j) < 0
  finish_next_pos : 0 < sarea O P (v (j+1))
  signs : ∀ k, lineWord v O P k = decide ((j-i).val < (k-i).val ∨ k=i)

private def codedWord (w : Fin 256) (i : Fin 8) : Bool := w.val.testBit i.val

private theorem codedWord_surj (w : Fin 8 → Bool) : ∃ c, codedWord c = w := by
  let bs := List.ofFn w
  let bits := BitVec.ofBoolListLE bs
  refine ⟨⟨bits.toNat, by simpa [bs] using bits.isLt⟩, funext fun i => ?_⟩
  change bits.getLsbD i.val = w i
  dsimp only [bits]
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  simp only [bs, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some, Fin.eta]

set_option maxSynthPendingDepth 16 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem transitions (w : Fin 8 → Bool) (hn : Nonalternating w)
    (hp : ∃ i, w i = true) (hm : ∃ j, w j = false) :
      ∃ i j : Fin 8, w i = true ∧ w (i+1) = false ∧ w j = false ∧ w (j+1) = true ∧
        ∀ k, w k = decide ((j-i).val < (k-i).val ∨ k=i) := by
  obtain ⟨k,rfl⟩ := codedWord_surj w
  revert k
  unfold Nonalternating
  decide +kernel

private def verticesOfCap (v : Fin 8 → Point) (i : Fin 8) : Set Point :=
  {v i,v (i+1),v (i+2),v (i+3)}

private theorem mem_cap {v : Fin 8 → Point} {i k : Fin 8}
    (h : k ∈ ([i,i+1,i+2,i+3] : List (Fin 8))) : v k ∈ verticesOfCap v i := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp [verticesOfCap]

private theorem short_in_cap :
    ∀ i j : Fin 8, (j-i).val ≤ 2 →
      ([i,i+1,j,j+1] : List (Fin 8)) ⊆ [i,i+1,i+2,i+3] := by decide +kernel

/-- The crossed edges place the whole interior segment in the hull of their endpoints. -/
theorem Crossings.in_hull {v : Fin 8 → Point} {O P : Point} {i j : Fin 8}
    (hc : Crossings v O P i j) (hO : InPolygon v O) (hP : InPolygon v P)
    {T : Set Point} (h₁ : v i ∈ T) (h₂ : v (i+1) ∈ T) (h₃ : v j ∈ T)
    (h₄ : v (j+1) ∈ T) : O ∈ convexHull ℝ T ∧ P ∈ convexHull ℝ T :=
  cap_contains_of_crossing_edges h₁ h₂ h₃ h₄
    (by simpa only [finRotate_apply] using hO i) (by simpa only [finRotate_apply] using hP j)
    hc.start_pos hc.start_next_neg hc.finish_neg hc.finish_next_pos

private theorem Placement.inside_cap_of_hull (p : Placement a h b c e f X) (i : Fin 8)
    (j : Fin 2) (hX : X ⟨j,by omega⟩ ∈ convexHull ℝ (verticesOfCap V i)) :
    InQuad (X ⟨j,by omega⟩) (V i) (V (i+1)) (V (i+2)) (V (i+3)) := by
  let Y := X (⟨j,by omega⟩ : Fin 4)
  have edge (k : Fin 8) : 0 < sarea (V k) (V (k+1)) Y := by
    apply lt_of_le_of_ne _ (p.chord_ne (i := k) (j := k+1) (by fin_cases k <;> decide) j).symm
    apply sarea_nonneg_of_hull hX
    intro u hu
    simp only [verticesOfCap,Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> apply p.vertex_edge_nonneg
  have add1 : i+1+1 = i+2 := by rw [add_assoc]; rfl
  have add2 : i+2+1 = i+3 := by rw [add_assoc]; rfl
  refine ⟨edge i,by simpa only [add1] using edge (i+1),by simpa only [add2] using edge (i+2),?_⟩
  apply lt_of_le_of_ne _ (p.chord_ne (i := i+3) (j := i) (by fin_cases i <;> decide) j).symm
  apply sarea_nonneg_of_hull hX
  intro u hu
  simp only [verticesOfCap,Set.mem_insert_iff,Set.mem_singleton_iff] at hu
  have e₀ : i+3+(5:Fin 8) = i := by simp only [add_assoc,show (3:Fin 8)+5=0 by decide,add_zero]
  have e₁ : i+3+(6:Fin 8) = i+1 := by rw [add_assoc]; rfl
  have e₂ : i+3+(7:Fin 8) = i+2 := by rw [add_assoc]; rfl
  rcases hu with rfl | rfl | rfl | rfl
  · rw [sarea_self₂₃]
  · simpa only [e₀,e₁] using (p.cyclic_area_pos (i+3)
      (by decide : (0:Fin 8)<5) (by decide : (5:Fin 8)<6)).le
  · simpa only [e₀,e₂] using (p.cyclic_area_pos (i+3)
      (by decide : (0:Fin 8)<5) (by decide : (5:Fin 8)<7)).le
  · rw [sarea_self₁₃]

/-- Each arc has at least three of the eight vertices. -/
theorem Placement.long_crossings (p : Placement a h b c e f X)
    (hO : InPolygon V (X 0)) (hP : InPolygon V (X 1))
    (hr : (X 2).1 < 1) (hk : (X 3).2 < 1) :
    ∃ i j : Fin 8, Crossings V (X 0) (X 1) i j ∧ 3 ≤ (j-i).val ∧ (j-i).val ≤ 5 := by
  obtain ⟨ht,hf⟩ := lineWord_both p.convex hO p.line_ne
  obtain ⟨i,j,h₁,h₂,h₃,h₄,hw⟩ := transitions (lineWord V (X 0) (X 1))
    (lineWord_nonalternating p.convex _ _) ht hf
  have hc : Crossings V (X 0) (X 1) i j :=
    ⟨lineWord_true.mp h₁,(lineWord_false (p.line_ne _)).mp h₂,
      (lineWord_false (p.line_ne _)).mp h₃,lineWord_true.mp h₄,hw⟩
  have hcontra (k : Fin 8) (h : ([i,i+1,j,j+1] : List (Fin 8)) ⊆ [k,k+1,k+2,k+3]) : False := by
    obtain ⟨ha,hb⟩ := hc.in_hull hO hP
      (mem_cap (h (by simp))) (mem_cap (h (by simp))) (mem_cap (h (by simp))) (mem_cap (h (by simp)))
    exact p.not_two_in_cap hr hk k (p.inside_cap_of_hull k 0 ha) (p.inside_cap_of_hull k 1 hb)
  refine ⟨i,j,hc,?_,?_⟩
  · by_contra! hl
    exact hcontra i (short_in_cap i j (by omega))
  · by_contra! hl
    have hs : ∀ i j : Fin 8, 5 < (j-i).val → (i-j).val ≤ 2 := by decide +kernel
    have h := short_in_cap j i (hs i j hl)
    apply hcontra j
    intro l hl
    apply h
    simpa only [List.mem_cons,List.mem_singleton,or_comm,or_left_comm,or_assoc] using hl

end Heilbronn.Ten.SixBoundary.OppositeCaps
