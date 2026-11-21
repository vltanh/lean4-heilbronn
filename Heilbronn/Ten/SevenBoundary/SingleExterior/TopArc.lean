module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.Projection
public import Heilbronn.Ten.SevenBoundary.SingleExterior.TwoArc
public import Heilbronn.Ten.Hulls.QuadrilateralOccupancy

/-! Exclusion of the two-vertex arc FG by the moving top-cap area. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior

open Nine.QuadrilateralHull (ConvexQuad InClosedQuad quadArea)
open SameUpperCap (capHull)
open EightBoundary (lineWord)

theorem closed_quad_of_mem {A B C D T : Point} (hq : ConvexQuad A B C D)
    (hT : T ∈ convexHull ℝ ({A,B,C,D} : Set Point)) : InClosedQuad T A B C D := by
  have all {L M : Point} (hA : 0 ≤ sarea L M A) (hB : 0 ≤ sarea L M B) (hC : 0 ≤ sarea L M C)
      (hD : 0 ≤ sarea L M D) : 0 ≤ sarea L M T := by
    apply EightBoundary.sarea_nonneg_of_hull hT
    intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl | rfl <;> assumption
  refine ⟨all (by rw [sarea_self₁₃]) (by rw [sarea_self₂₃]) hq.1.le ?_,
    all ?_ (by rw [sarea_self₁₃]) (by rw [sarea_self₂₃]) hq.2.1.le,
    all hq.2.2.1.le ?_ (by rw [sarea_self₁₃]) (by rw [sarea_self₂₃]),
    all (by rw [sarea_self₂₃]) hq.2.2.2.le ?_ (by rw [sarea_self₁₃])⟩
  · rw [sarea_cycle D A B]; exact hq.2.2.2.le
  · rw [sarea_cycle]; exact hq.1.le
  · rw [sarea_cycle]; exact hq.2.1.le
  · rw [sarea_cycle]; exact hq.2.2.1.le

theorem mem_of_closed_quad {A B C D T : Point} (hq : ConvexQuad A B C D)
    (hT : InClosedQuad T A B C D) : T ∈ convexHull ℝ ({A,B,C,D} : Set Point) := by
  by_cases h : 0 ≤ sarea A C T
  · have hd : 0 < sarea A C D := by simpa only [sarea_cycle A C D] using hq.2.2.1
    apply convexHull_mono _ (mem_convexHull_of_sarea hd hT.2.2.1 hT.2.2.2 h)
    intro Y hY
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at *
    tauto
  · have hc : 0 ≤ sarea C A T := by rw [sarea_swap₁₂]; exact neg_nonneg.mpr (le_of_not_ge h)
    apply convexHull_mono _ (mem_convexHull_of_sarea hq.1 hT.2.1 hc hT.1)
    intro Y hY
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at *
    tauto

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => capHull a h b c d e f G

/-- A two-vertex arc at the top is impossible in either height order. -/
theorem Setting.no_two_in_top_cap (S : Setting a h b c d e f G O P)
    (hO : O ∈ twoCap V 5) (hP : P ∈ twoCap V 5) : False := by
  have hV := S.hull_convex
  have ht : ConvexQuad (V 4) (V 5) (V 6) (V 7) := by
    refine ⟨hV 4 5 6 (by decide) (by decide),hV 5 6 7 (by decide) (by decide),?_,?_⟩
    · rw [sarea_cycle]; exact hV 4 6 7 (by decide) (by decide)
    · rw [sarea_cycle (V 5) (V 7) (V 4),sarea_cycle (V 4) (V 5) (V 7)]
      exact hV 4 5 7 (by decide) (by decide)
  have hO := closed_quad_of_mem ht hO
  have hP := closed_quad_of_mem ht hP
  let sel : Fin 6 → Fin 10 := ![5,6,7,1,8,9]
  have hmin : 93 / 2000 ≤ minTriangleArea ![V 4,V 5,V 6,V 7,O,P] :=
    min_sub (threshold_lt_Astar.le.trans S.clearance) _ sel (by decide) (by decide)
      (fun i => by fin_cases i <;> simp [sel,capHull,sevenConfig])
  have hlow := (Nine.QuadrilateralHull.minTriangleArea_six_le_quadArea_div_eight ht hO hP).1
  linarith only [S.top_cap_area, hlow, hmin]

theorem Setting.no_top_two_arc (S : Setting a h b c d e f G O P) (reverse : Bool)
    (hs : ∀ j, xor reverse (lineWord V O P j) = arcWord 5 1 j) : False := by
  obtain ⟨hO,hP⟩ := S.in_two_cap 5 reverse hs
  exact S.no_two_in_top_cap hO hP

end
end Heilbronn.Ten.SevenBoundary.SingleExterior
