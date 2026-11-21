module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Crossings

/-! Intersecting a crossing segment with the upper contact quadrilateral. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open EightBoundary (cap_contains_of_crossing_edges positive_of_hull)

private theorem adjacent_clip {A B C P Q : Point}
    (hp₁ : 0 < sarea A B P) (hp₂ : 0 < sarea B C P)
    (hq₁ : 0 < sarea A B Q) (hq₂ : 0 < sarea B C Q)
    (hs : (0 < sarea A P Q ∧ sarea B P Q < 0 ∧ 0 < sarea C P Q) ∨
      (sarea A P Q < 0 ∧ 0 < sarea B P Q ∧ sarea C P Q < 0)) :
    P ∈ convexHull ℝ ({A,B,C} : Set Point) ∧ Q ∈ convexHull ℝ ({A,B,C} : Set Point) := by
  have obtain_clip {X Y : Point} (hx : 0 < sarea A B X) (hy : 0 < sarea B C Y)
      (ha : 0 < sarea A X Y) (hb : sarea B X Y < 0) (hc : 0 < sarea C X Y) :
      X ∈ convexHull ℝ ({A,B,C} : Set Point) ∧ Y ∈ convexHull ℝ ({A,B,C} : Set Point) := by
    apply cap_contains_of_crossing_edges (A := A) (B := B) (C := B) (D := C)
      (by simp) (by simp) (by simp) (by simp) hx hy
    · rwa [sarea_cycle]
    · rwa [sarea_cycle]
    · rwa [sarea_cycle]
    · rwa [sarea_cycle]
  rcases hs with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · exact obtain_clip hp₁ hq₂ ha hb hc
  · exact and_comm.mp (obtain_clip hq₁ hp₂
      (by rwa [sarea_swap₂₃,neg_pos]) (by rwa [sarea_swap₂₃,neg_lt_zero]) (by rwa [sarea_swap₂₃,neg_pos]))

def clipTriangle (u v : Fin 7) : Option (Fin 7 × Fin 7 × Fin 7) :=
  if (u,v) ∈ ([(0,5),(1,5)] : List (Fin 7 × Fin 7)) then some (5,6,2)
  else if (u,v) ∈ ([(0,3),(2,6),(3,6)] : List (Fin 7 × Fin 7)) then some (6,2,4)
  else if (u,v) = (2,4) then some (2,4,5)
  else none

private theorem clip_rows (u v i j k : Fin 7) (h : clipTriangle u v = some (i,j,k)) :
    (((u,v) = (0,5) ∨ (u,v) = (1,5)) ∧ (i,j,k) = (5,6,2)) ∨
    (((u,v) = (0,3) ∨ (u,v) = (2,6) ∨ (u,v) = (3,6)) ∧ (i,j,k) = (6,2,4)) ∨
    ((u,v) = (2,4) ∧ (i,j,k) = (2,4,5)) := by
  unfold clipTriangle at h
  split at h
  · have hm : (u,v) ∈ ([(0,5),(1,5)] : List (Fin 7 × Fin 7)) := by assumption
    exact Or.inl ⟨(List.mem_cons.mp hm).imp_right List.mem_singleton.mp,(Option.some.inj h).symm⟩
  split at h
  · have hm : (u,v) ∈ ([(0,3),(2,6),(3,6)] : List (Fin 7 × Fin 7)) := by assumption
    exact Or.inr (Or.inl ⟨(List.mem_cons.mp hm).imp_right
      (fun hm => (List.mem_cons.mp hm).imp_right List.mem_singleton.mp),(Option.some.inj h).symm⟩)
  split at h
  · exact Or.inr (Or.inr ⟨‹(u,v) = (2,4)›,(Option.some.inj h).symm⟩)
  · contradiction

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => hull a h b c e f X
local notation "Q" => X 1
local notation "R" => X 2

theorem Setting.clipped_triangle (S : Setting a h b c e f X) {u v i j k : Fin 7}
    (hc : Crosses V Q R u v) (hclip : clipTriangle u v = some (i,j,k)) :
    let T : Set Point := {V i,V j,V k}
    Q ∈ convexHull ℝ T ∧ R ∈ convexHull ℝ T := by
  rcases clip_rows u v i j k hclip with ⟨hr,ht⟩ | ⟨hr,ht⟩ | ⟨hr,ht⟩
  · simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl,rfl,rfl⟩ := ht
    apply adjacent_clip S.upperQ.2.2.2 S.upperQ.1 S.upperR.2.2.2 S.upperR.1
    apply Or.inr
    rcases hr with hr | hr
    all_goals
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hr
      exact ⟨hc.negative (i := 5) (by decide),hc.positive (i := 6) (by decide),
        hc.negative (i := 2) (by decide)⟩
  · simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl,rfl,rfl⟩ := ht
    apply adjacent_clip S.upperQ.1 S.upperQ.2.1 S.upperR.1 S.upperR.2.1
    rcases hr with hr | hr | hr
    all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj hr
    · exact Or.inl ⟨hc.positive (i := 6) (by decide),hc.negative (i := 2) (by decide),
        hc.positive (i := 4) (by decide)⟩
    · exact Or.inr ⟨hc.negative (i := 6) (by decide),hc.positive (i := 2) (by decide),
        hc.negative (i := 4) (by decide)⟩
    · exact Or.inr ⟨hc.negative (i := 6) (by decide),hc.positive (i := 2) (by decide),
        hc.negative (i := 4) (by decide)⟩
  · simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl,rfl,rfl⟩ := ht
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hr
    exact adjacent_clip S.upperQ.2.1 S.upperQ.2.2.1 S.upperR.2.1 S.upperR.2.2.1
      (Or.inl ⟨hc.positive (i := 2) (by decide),hc.negative (i := 4) (by decide),hc.positive (i := 5) (by decide)⟩)

theorem Setting.chord_of_clip (S : Setting a h b c e f X) {u v i j k m n : Fin 7}
    (hc : Crosses V Q R u v) (hclip : clipTriangle u v = some (i,j,k)) (hmn : m ≠ n)
    (hi : i = m ∨ i = n ∨ cyclic m n i) (hj : j = m ∨ j = n ∨ cyclic m n j)
    (hk : k = m ∨ k = n ∨ cyclic m n k) :
    0 < sarea (V m) (V n) Q ∧ 0 < sarea (V m) (V n) R := by
  have pos (l : Fin 7) (hl : l = m ∨ l = n ∨ cyclic m n l) :
      0 ≤ sarea (V m) (V n) (V l) := by
    rcases hl with rfl | rfl | h
    · rw [sarea_self₁₃]
    · rw [sarea_self₂₃]
    · exact (S.cyclic_pos h).le
  have hS : ∀ T ∈ ({V i,V j,V k} : Set Point), 0 ≤ sarea (V m) (V n) T := by
    intro T hT
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl
    · exact pos i hi
    · exact pos j hj
    · exact pos k hk
  obtain ⟨hQ,hR⟩ := S.clipped_triangle hc hclip
  obtain ⟨hQ',hR'⟩ := S.hull_chord_ne hmn
  exact ⟨positive_of_hull hQ hS hQ',positive_of_hull hR hS hR'⟩

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
