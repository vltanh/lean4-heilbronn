module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CapOccupancy
public import Heilbronn.Ten.Hulls.TriangleSpread

/-! The two-occupant triangle spread bound at the actual octagon vertices. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open Nine.SixBoundaryTwoSideUpper (octagonXY)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "P" => X 0
local notation "Q" => X 1
local notation "τ" => (93/1000 : ℝ)

/-- The triangle spread factor in the two opposite-side tables.
The same-side line distances are retained as absolute signed determinants. -/
theorem Placement.triangle_spread (p : Placement a h b c e f X) {i j k : Fin 8}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hP : InTriangle P (V i) (V j) (V k)) (hQ : InTriangle Q (V i) (V j) (V k))
    (hl : (0 < sarea P Q (V i) ∧ sarea P Q (V j) < 0 ∧ sarea P Q (V k) < 0) ∨
      (sarea P Q (V i) < 0 ∧ 0 < sarea P Q (V j) ∧ 0 < sarea P Q (V k))) :
    (109/20)*τ + |sarea P Q (V j)| + |sarea P Q (V k)| ≤ sarea (V i) (V j) (V k) := by
  have ht : ∀ i : Fin 8, vertexIndex i ≠ 6 ∧ vertexIndex i ≠ 7 := by decide +kernel
  have hm : 93/2000 ≤ minTriangleArea ![V i,V j,V k,P,Q] := by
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
  rcases hl with ⟨hi,hj,hk⟩ | ⟨hi,hj,hk⟩
  · have hm' : 93/2000 ≤ minTriangleArea ![V i,V j,V k,Q,P] :=
      min_sub hm _ ![0,1,2,4,3] (by decide) (by decide) (fun l => by fin_cases l <;> rfl)
    rw [abs_of_neg hj,abs_of_neg hk]
    rw [sarea_cycle (V i)] at hi
    rw [sarea_cycle (V j)] at hj ⊢
    rw [sarea_cycle (V k)] at hk ⊢
    have h := TriangleSpread.isolated_vertex (s := τ) (by norm_num) hQ hP
      (by norm_num at hm' ⊢; exact hm')
      (by rw [sarea_swap₂₃]; exact neg_lt_zero.mpr hi)
      (by rw [sarea_swap₂₃]; exact neg_pos.mpr hj)
      (by rw [sarea_swap₂₃]; exact neg_pos.mpr hk)
    rw [sarea_swap₂₃ (V j) P Q,sarea_swap₂₃ (V k) P Q] at h
    linarith only [h]
  · rw [abs_of_pos hj,abs_of_pos hk]
    rw [sarea_cycle (V i)] at hi
    rw [sarea_cycle (V j)] at hj ⊢
    rw [sarea_cycle (V k)] at hk ⊢
    have h := TriangleSpread.isolated_vertex (s := τ) (by norm_num) hP hQ
      (by norm_num at hm ⊢; exact hm) hi hj hk
    linarith only [h]

end Heilbronn.Ten.SixBoundary.OppositeCaps
